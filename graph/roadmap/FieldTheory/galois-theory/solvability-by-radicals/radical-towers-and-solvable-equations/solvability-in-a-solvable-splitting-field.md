# Solvability descends to a polynomial that splits in a solvable splitting field

Let $p,q\in F[X]$ for a field $F$, and write $L_q$ for a splitting field of $q$ over $F$. Suppose $p$ splits over $L_q$. If the group of $F$-automorphisms of $L_q$ is solvable, then so is the group of $F$-automorphisms of a splitting field of $p$. No divisibility relation between $p$ and $q$, or separability of either polynomial, is assumed.

## Sources

- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, proof of Theorem 5.34, p. 77, reduction in the forward implication to finding a solvable Galois extension in which the polynomial splits. This is the characteristic-zero setting; the declaration uses the splitting field of a second polynomial over an arbitrary field.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [gal_isSolvable_of_splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/AbelRuffini.lean#L59 "gal_isSolvable_of_splits").
