# Artin's degree formula for a fixed field

Let a finite group $G$ act faithfully by field automorphisms on a field $E$: distinct elements of $G$ give distinct automorphisms. Write $E^G$ for the subfield fixed by every element of $G$. Then the dimension of $E$ over $E^G$ is the order of $G$:

$$
[E:E^G]=|G|.
$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, Corollary 3.11 (Artin’s theorem), degree formula, p. 38; see also the chain of equalities in the proof of Corollary 3.5, p. 37; for a finite subgroup of the automorphism group.
- [Mathlib’s fixed-field degree formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Fixed.lean#L342 "FixedPoints.finrank_eq_card"), for a faithful action of a finite group.
