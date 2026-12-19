# Intermediate fields of an extension

Let $L/K$ be a field extension. An intermediate field consists of a $K$-subalgebra of $L$ closed under inversion in $L$. Its carrier contains the image of $K$, in particular $0$ and $1$, and is closed under addition, negation and multiplication. These operations and inversion are inherited from $L$, with $0^{-1}=0$.

## Idea

Inside the rational function field $K(t)$, the polynomial ring $K[t]$ contains the constants and is closed under sums and products. It is not an intermediate field: it contains $t$ but not $1/t$.

## Statements

- [Subfields containing the image of the base field](subfields-containing-the-image-of-the-base-field.md) — `IntermediateField`.

## In Mathlib

- [Transport an intermediate field along the upper map of a field tower](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IntermediateField/ExtendRight.lean#L47 "IntermediateField.extendRight") — uses the same intermediate field farther up a tower by taking its image under the upper field embedding.
