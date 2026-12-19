# Intermediate fields of an extension

Let $L/K$ be a field extension. An intermediate field consists of a $K$-subalgebra of $L$ closed under inversion in $L$. Its carrier contains the image of $K$, in particular $0$ and $1$, and is closed under addition, negation and multiplication. These operations and inversion are inherited from $L$, with $0^{-1}=0$.

## Idea

Think of testing a proposed carrier inside the larger field: one uses the ambient operations rather than inventing multiplication or inversion for its elements.

## Statements

- [Subfields containing the image of the base field](subfields-containing-the-image-of-the-base-field.md) — `IntermediateField`.

## In Mathlib

- [Transport an intermediate field along the upper map of a field tower](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IntermediateField/ExtendRight.lean#L47 "IntermediateField.extendRight")
