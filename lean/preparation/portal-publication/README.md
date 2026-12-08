# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Banakh–Ravsky Problems 1 and 4 on zero-sum subsets of decomposable sets

## Original statement

    Let $G$ be an abelian group and let $D\subseteq G$ be a finite nonempty set with $D\subseteq D+D$, where $D+D=\{x+y:x,y\in D\}$. Must there exist a subset $Z$ satisfying
    
    $$
    \varnothing\ne Z\subseteq D,\qquad \sum_{z\in Z} z=0.
    $$
    
    Equivalently, if $z(D)$ is the least size of a nonempty zero-sum subset of $D$ and is $|D|+1$ when no such subset exists, must $z(D)\le |D|$?

## Source or original work

    Taras Banakh and Alex Ravsky, Zero-sum subsets of decomposable sets in Abelian groups, arXiv:1903.03577v3, 2 May 2019. §1, p. 1, definition of decomposability and Problem 1. §1, p. 2, definition of z(D) and Problem 4, expressly stated as a reformulation. The introduction credits Gjergji Zaimi’s 2010 MathOverflow post for the real-number case. Vsevolod F. Lev, János Nagy and Péter Pál Pach, Sum-full sets are not zero-sum-free, arXiv:2101.02586v1, 7 January 2021. Theorem 1 proves the assertion for every abelian group and every finite nonempty sum-full subset.

## Definitions and assumptions

    The group $G$ is arbitrary. For every $d\in D$, there are $x,y\in D$ with $d=x+y$, and $x=y$ is allowed. The zero-sum subset may be all of $D$, and each of its elements is counted once.
