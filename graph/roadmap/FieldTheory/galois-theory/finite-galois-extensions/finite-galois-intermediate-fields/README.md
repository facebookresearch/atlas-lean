# Finite Galois intermediate fields

For an arbitrary field extension $K/k$, a finite Galois intermediate field consists of an intermediate field $L$ of $K/k$, together with the conditions that $L$ is finite-dimensional, normal and separable over $k$. As an intermediate field it contains the image of $k$ and inherits its field operations, zero and one from $K$. There is no finiteness, normality or separability assumption on the ambient extension $K/k$.

## Idea

Suppose the ambient extension $K/k$ is Galois and we want to work with just a finite set of its elements. Adjoin them to $k$, then take the normal closure of the resulting field inside $K$. This [construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/GaloisClosure.lean#L106 "FiniteGaloisIntermediateField.adjoin") gives a finite Galois intermediate field [containing the chosen elements](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/GaloisClosure.lean#L123 "FiniteGaloisIntermediateField.subset_adjoin"), even when $K/k$ is infinite.

## Statements

- [An intermediate field with finiteness and Galois conditions](an-intermediate-field-with-finiteness-and-galois.md) — `FiniteGaloisIntermediateField`.
