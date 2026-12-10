# Artin's degree formula for a fixed field

Let $G$ be a finite subgroup of the field automorphisms of $E$, and write $E^G$ for its fixed field. The dimension of $E$ as a vector space over $E^G$ is $|G|$:

$$
[E:E^G]=|G|.
$$

## Remarks

Mathlib states the [degree formula](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Fixed.lean#L342 "FixedPoints.finrank_eq_card") for a finite group acting faithfully on a field by semiring automorphisms. For a subgroup of field automorphisms the action is faithful by definition.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, Corollary 3.11 (Artin’s theorem), degree formula, p. 38; see also the chain of equalities in the proof of Corollary 3.5, p. 37.
