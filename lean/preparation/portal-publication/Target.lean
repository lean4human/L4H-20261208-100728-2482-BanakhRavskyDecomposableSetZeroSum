import Mathlib.Algebra.BigOperators.Group.Finset.Basic

universe u

/-- The affirmative answer to Banakh–Ravsky Problems 1 and 4. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (D : Finset G),
    D.Nonempty →
    (∀ d ∈ D, ∃ x ∈ D, ∃ y ∈ D, d = x + y) →
    ∃ Z : Finset G, Z ⊆ D ∧ Z.Nonempty ∧ Z.sum id = 0
