# Fibrations of bounded below cochain complexes

In the category of bounded below integer-graded cochain complexes in an abelian category, with the injective fibration class, a map is a fibration if and only if in every degree its component is an epimorphism with injective kernel.

## Idea

Degreewise projection from a direct sum onto its second summand passes the test when every term of the first summand is injective: the discarded summand is the kernel.

## Statements

- [The degreewise fibration criterion](the-degreewise-fibration-criterion.md) — `CochainComplex.Plus.modelCategoryQuillen.fibration_iff`.

## In Mathlib

- [The componentwise epimorphism and kernel condition (`CochainComplex.degreewiseEpiWithInjectiveKernel`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Factorizations/Basic.lean#L48 "CochainComplex.degreewiseEpiWithInjectiveKernel")
