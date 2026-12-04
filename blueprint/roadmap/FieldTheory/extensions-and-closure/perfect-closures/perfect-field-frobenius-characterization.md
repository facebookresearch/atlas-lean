# Frobenius characterization of perfect fields

A field of prime characteristic p is perfect if and only if every element is a p-th power, equivalently Frobenius is bijective.

## Proof sketch

Frobenius is injective in a field, so surjectivity is equivalent to bijectivity. The bijective-power predicate expresses that condition. The two exact perfect-field/characteristic-power comparisons prove the equivalence, with prime characteristic stated and characteristic-zero comparisons kept separate.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Perfect fields](perfect-field.md)
- [The bijective-power predicate](bijective-power-predicate.md)

## Proof depends on

- [Perfect fields have bijective characteristic-power maps](perfect-field-to-bijective-characteristic-power.md)
- [Bijective characteristic powers imply perfectness](bijective-characteristic-power-to-perfect-field.md)

## Sources

- J. S. Milne, Fields and Galois Theory, version 5.10 (September 2022) — [source edition](https://www.jmilne.org/math/CourseNotes/FT.pdf), Propositions2.18–2.24, especially2.24 and its full polynomial proof, pp32–33.
- Mathlib, pinned fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Perfect.lean), PerfectRing.toPerfectField291–298 and PerfectField.toPerfectRing311–330.
