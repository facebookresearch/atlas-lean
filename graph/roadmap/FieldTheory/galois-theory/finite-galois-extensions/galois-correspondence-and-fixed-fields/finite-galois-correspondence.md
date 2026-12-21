# The order-reversing Galois correspondence

Let $E/F$ be a finite Galois extension, with $G=\operatorname{Gal}(E/F)$ the group of automorphisms of $E$ fixing $F$. Intermediate fields $F\subseteq M\subseteq E$ and subgroups $H\leq G$ correspond by mutually inverse assignments: $M$ goes to the subgroup fixing every element of $M$, and $H$ goes to its fixed field $E^H$. For subgroups $H_1,H_2\leq G$, one has $H_1\subseteq H_2$ exactly when $E^{H_2}\subseteq E^{H_1}$.

## Remarks

Mathlib packages the [correspondence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Basic.lean#L370 "IsGalois.intermediateFieldEquivSubgroup") as an order isomorphism from the intermediate fields to the subgroup lattice with its order reversed.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, Theorem 3.17, opening assertion and part (a), pp. 39–40.
