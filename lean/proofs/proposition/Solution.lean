import Target
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Choose

open Finset

universe u

variable {α : Type u} [DecidableEq α]

theorem LNP.unit {s : Finset α} {f : α → ℤ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hs : ∑ x ∈ s, f x = 1) :
    ∃ j ∈ s, f j = 1 ∧ ∀ x ∈ s, x ≠ j → f x = 0 := by
  obtain ⟨j, hj, h⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ s, f x ≠ 0 by omega)
  have ht := sum_erase_add _ f hj
  have hp : ∀ x ∈ s.erase j, 0 ≤ f x := fun x hx => hf x (mem_of_mem_erase hx)
  have ha := sum_nonneg hp
  have hb := hf j hj
  refine ⟨j, hj, by omega, ?_⟩
  intro x hx hne
  exact (sum_eq_zero_iff_of_nonneg hp).mp (by omega) x (mem_erase.mpr ⟨hne, hx⟩)

theorem LNP.rows (s : Finset α) (hs : s.Nonempty) (M : α → α → ℤ)
    (diag : ∀ i ∈ s, -1 ≤ M i i)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ M i j)
    (row : ∀ i ∈ s, ∑ j ∈ s, M i j = 1) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ j ∈ s, (∑ i ∈ t, M i j) = 0 ∨ (∑ i ∈ t, M i j) = 1 := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
  by_cases pos : ∃ i ∈ s, 0 ≤ M i i
  · obtain ⟨i, hi, h⟩ := pos
    have nn : ∀ j ∈ s, 0 ≤ M i j := by
      intro j hj
      by_cases he : i = j
      · exact he ▸ h
      exact off i hi j hj he
    obtain ⟨k, _, hk, hz⟩ := LNP.unit nn (row i hi)
    refine ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty _, ?_⟩
    intro j hj
    simp only [sum_singleton]
    by_cases e : j = k
    · exact Or.inr (e.symm ▸ hk)
    exact Or.inl (hz j hj e)
  have neg : ∀ i ∈ s, M i i = -1 := by
    intro i hi
    have h := diag i hi
    have hn : ¬ 0 ≤ M i i := fun he => pos ⟨i, hi, he⟩
    omega
  by_cases big : ∀ j ∈ s, 1 ≤ ∑ i ∈ s, M i j
  · have h : (∑ _j ∈ s, (1 : ℤ)) = ∑ j ∈ s, ∑ i ∈ s, M i j := by
      rw [sum_comm (s := s) (t := s)]
      exact sum_congr rfl fun i hi => (row i hi).symm
    exact ⟨s, Subset.rfl, hs, fun j hj =>
      Or.inr (((sum_eq_sum_iff_of_le big).mp h) j hj).symm⟩
  push Not at big
  obtain ⟨i, hi, small⟩ := big
  let a := s.erase i
  have ha : a.Nonempty := by
    have v := sum_erase_add s (M i) hi
    rw [neg i hi, row i hi] at v
    obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ y ∈ s.erase i, M i y ≠ 0 by omega)
    exact ⟨x,hx⟩
  have asub : a ⊂ s := erase_ssubset hi
  have nn : ∀ r ∈ a, 0 ≤ M r i := fun r hr => off r (asub.1 hr) i hi (mem_erase.mp hr).1
  by_cases zero : ∑ r ∈ a, M r i = 0
  · have van := (sum_eq_zero_iff_of_nonneg nn).mp zero
    have rs : ∀ r ∈ a, ∑ x ∈ a, M r x = 1 := by
      intro r hr
      have h := sum_erase_add s (M r) hi
      rw [van r hr, add_zero, row r (asub.1 hr)] at h
      exact h
    obtain ⟨t,ht,ne,H⟩ := ih a asub ha M (fun r hr => diag r (asub.1 hr))
      (fun r hr x hx => off r (asub.1 hr) x (asub.1 hx)) rs
    refine ⟨t, ht.trans asub.1, ne, ?_⟩
    intro x hx
    by_cases e : x = i
    · subst x
      exact Or.inl (sum_eq_zero fun r hr => van r (ht hr))
    exact H x (mem_erase.mpr ⟨e,hx⟩)
  have one : ∑ r ∈ a, M r i = 1 := by
    have h := sum_erase_add s (fun r => M r i) hi
    have l := sum_nonneg nn
    have e := neg i hi
    unfold a at *
    omega
  obtain ⟨j, hj, ji, van⟩ := LNP.unit nn one
  let b := a.erase j
  have bs : b ⊂ s := (erase_ssubset hj).trans asub
  have js := asub.1 hj
  have jnn : ∀ x ∈ b, 0 ≤ M j x := fun x hx =>
    off j js x (bs.1 hx) (mem_erase.mp hx).1.symm
  have jos : ∑ x ∈ b, M j x = 1 := by
    have h := sum_erase_add s (M j) hi
    have g := sum_erase_add a (M j) hj
    rw [row j js, ji] at h
    rw [neg j js] at g
    unfold b
    change (∑ x ∈ a, M j x) + 1 = 1 at h
    omega
  obtain ⟨k,hk,jk,rest⟩ := LNP.unit jnn jos
  -- Merge column j into k and discard the two distinguished rows.
  let N := fun r x => M r x + if x = k then M r j else 0
  have vn : ∀ r ∈ b, M r i = 0 :=
    fun r hr => van r (mem_of_mem_erase hr) (mem_erase.mp hr).1
  have inc : ∀ r ∈ b, ∀ x, M r x ≤ N r x := by
    intro r hr x
    have h := off r (bs.1 hr) j js (mem_erase.mp hr).1
    unfold N
    split <;> omega
  have rs : ∀ r ∈ b, ∑ x ∈ b, N r x = 1 := by
    intro r hr
    have h := sum_erase_add s (M r) hi
    rw [row r (bs.1 hr), vn r hr, add_zero] at h
    have g := sum_erase_add a (M r) hj
    simp only [N, sum_add_distrib, sum_ite_eq', hk, ite_true]
    exact g.trans h
  obtain ⟨t,ht,ne,H⟩ := ih b bs ⟨k,hk⟩ N
    (fun r hr => (diag r (bs.1 hr)).trans (inc r hr r))
    (fun r hr x hx e => (off r (bs.1 hr) x (bs.1 hx) e).trans (inc r hr x)) rs
  have ti : ∑ r ∈ t, M r i = 0 := sum_eq_zero fun r hr => vn r (ht hr)
  have tj : 0 ≤ ∑ r ∈ t, M r j :=
    sum_nonneg fun r hr => off r (bs.1 (ht hr)) j js (mem_erase.mp (ht hr)).1
  have tk : -1 ≤ ∑ r ∈ t, M r k := by
    by_cases e : k ∈ t
    · have p : 0 ≤ ∑ r ∈ t.erase k, M r k := by
        apply sum_nonneg
        intro r hr
        exact off r (bs.1 (ht (mem_of_mem_erase hr))) k (bs.1 hk) (mem_erase.mp hr).1
      have q := sum_erase_add t (fun r => M r k) e
      have d := neg k (bs.1 hk)
      omega
    exact le_trans (by decide : (-1:ℤ) ≤ 0) (sum_nonneg fun r hr =>
      off r (bs.1 (ht hr)) k (bs.1 hk) (fun h => e (h ▸ hr)))
  have pair := H k hk
  simp only [N, ite_true, sum_add_distrib] at pair
  have other : ∀ x ∈ b, x ≠ k →
      (∑ r ∈ t, M r x) = 0 ∨ (∑ r ∈ t, M r x) = 1 := by
    intro x hx e
    simpa only [N, e, ite_false, add_zero] using H x hx
  by_cases bad : (∑ r ∈ t, M r k) < 0 ∨ 1 < ∑ r ∈ t, M r j
  · refine ⟨insert j t, insert_subset js (ht.trans bs.1), insert_nonempty _ _, ?_⟩
    intro x hx
    rw [sum_insert (show j ∉ t from fun h => (mem_erase.mp (ht h)).1 rfl)]
    by_cases xi : x = i
    · subst x
      rw [ji, ti]
      exact Or.inr (add_zero _)
    by_cases xj : x = j
    · subst x
      rw [neg j js]
      omega
    by_cases xk : x = k
    · subst x
      rw [jk]
      omega
    have xb : x ∈ b := mem_erase.mpr ⟨xj,mem_erase.mpr ⟨xi,hx⟩⟩
    rw [rest x xb xk, zero_add]
    exact other x xb xk
  refine ⟨t, ht.trans bs.1, ne, ?_⟩
  intro x hx
  by_cases xi : x = i
  · subst x
    exact Or.inl ti
  by_cases xj : x = j
  · subst x
    omega
  by_cases xk : x = k
  · subst x
    omega
  exact other x (mem_erase.mpr ⟨xj,mem_erase.mpr ⟨xi,hx⟩⟩) xk

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro G _ D hd h
  have reps : ∀ d ∈ D, ∃ x y : G, x ∈ D ∧ y ∈ D ∧ d = x + y := by
    intro d hD
    obtain ⟨x,hx,y,hy,e⟩ := h d hD
    exact ⟨x,y,hx,hy,e⟩
  choose! x y hx hy he using reps
  let δ := fun a b : G => if b = a then (1 : ℤ) else 0
  let M := fun d b => δ (x d) b + δ (y d) b - δ d b
  have nn : ∀ a b, 0 ≤ δ a b := by
    intro a b
    unfold δ
    split <;> decide
  have diag : ∀ d ∈ D, -1 ≤ M d d := by
    intro d _
    have H : δ d d = 1 := by simp [δ]
    have h₁ := nn (x d) d
    have h₂ := nn (y d) d
    unfold M
    omega
  have off : ∀ d ∈ D, ∀ b ∈ D, d ≠ b → 0 ≤ M d b := by
    intro d _ b _ e
    have H : δ d b = 0 := by simp [δ,e.symm]
    unfold M
    rw [H, sub_zero]
    exact add_nonneg (nn _ _) (nn _ _)
  have row : ∀ d ∈ D, ∑ b ∈ D, M d b = 1 := by
    intro d hd'
    simp [M, δ, sum_sub_distrib, sum_add_distrib, hx d hd', hy d hd', hd']
  obtain ⟨t, ht, ne, col⟩ := LNP.rows D hd M diag off row
  let c := fun b => ∑ d ∈ t, M d b
  refine ⟨D.filter (fun b => c b = 1), filter_subset _ _, ?_, ?_⟩
  · have total : ∑ b ∈ D, c b = (t.card : ℤ) := by
      unfold c
      rw [sum_comm]
      simpa using sum_congr (s₁ := t) rfl (fun d hd' => row d (ht hd'))
    obtain ⟨b,hb,e⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ b ∈ D, c b ≠ 0 by rw [total]; exact_mod_cast ne.card_pos.ne')
    exact ⟨b, mem_filter.mpr ⟨hb, (col b hb).resolve_left e⟩⟩
  · have dot : ∀ a ∈ D, ∑ b ∈ D, δ a b • b = a := by
      intro a ha
      simp [δ, ite_smul, ha]
    rw [sum_filter]
    calc
      _ = ∑ b ∈ D, c b • b := by
        apply sum_congr rfl
        intro b hb
        rcases (show c b = 0 ∨ c b = 1 from col b hb) with w | w <;> simp [w]
      _ = 0 := by
        simp only [c, sum_smul]
        rw [sum_comm]
        apply sum_eq_zero
        intro d hd'
        have hD := ht hd'
        simp only [M, sub_smul, add_smul, sum_sub_distrib, sum_add_distrib,
          dot _ (hx d hD), dot _ (hy d hD), dot d hD]
        exact sub_eq_zero.mpr (he d hD).symm
