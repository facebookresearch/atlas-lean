# Roots of separable polynomials in a separably closed field

Let $k$ be a separably closed field and $f\in k[X]$ a polynomial coprime to its formal derivative. If the degree of $f$ is not zero, then there is $a\in k$ with $f(a)=0$. The degree here takes the value $-\infty$ for the zero polynomial, which does not meet the separability hypothesis over a field.

## Idea

The root must lie in the given field. Compare this with constructing a larger field in which a root has been adjoined.

## Statements

- [Finding a root of a separable polynomial](finding-a-root-of-a-separable-polynomial.md) — `IsSepClosed.exists_root`.

## In Mathlib

- [Roots of unity when the order is nonzero in the separably closed field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/AlgebraicallyClosed.lean#L29 "IsSepClosed.hasEnoughRootsOfUnity") — applies the separably closed field’s splitting property to roots of unity: if the image of $n$ in the field is nonzero, then $X^n-1$ is [separable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L411 "Polynomial.separable_X_pow_sub_C").
