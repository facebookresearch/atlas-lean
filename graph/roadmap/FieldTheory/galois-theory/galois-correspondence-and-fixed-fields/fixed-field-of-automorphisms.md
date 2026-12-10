# Fixed field of a group of automorphisms

Let $G$ be a subgroup of the automorphism group of a field $E$. Its *fixed field* $E^G$ is the subfield consisting of those $x\in E$ for which $\sigma(x)=x$ for every $\sigma\in G$.

## Remarks

Mathlib constructs the [fixed subfield](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Fixed.lean#L103 "FixedPoints.subfield") more generally for a monoid acting on a field by unital semiring endomorphisms. If the automorphisms fix a given base field, [the intermediate-field construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Basic.lean#L207 "IntermediateField.fixedField") records that base field as well.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 3, p. 36, definition immediately before Theorem 3.4.
