# The strict derivative of the local inverse

Let $E,F$ be normed spaces over a nontrivially normed field, with $E$ complete. Suppose $f:E→F$ has strict derivative $A$ at $a∈E$, where $A:E→F$ is a continuous linear equivalence. Strict differentiation controls the linearisation error between two points as both tend to $a$. Then the local inverse supplied by the inverse function theorem has strict derivative $A^{-1}$ at $f(a)$.

## Idea

For an invertible linear map the linearisation has no error: the local inverse is represented near the base point by the inverse linear map itself.

## Statements

- [The local inverse has the inverse strict derivative](the-local-inverse-has-the-inverse-strict-derivat.md) (`HasStrictFDerivAt.to_localInverse`)

## In Mathlib

- [`ContDiffAt.to_localInverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean#L66 "ContDiffAt.to_localInverse") — Over real or complex scalars, let the domain be complete. If a map is $C^n$ at a point for $n≠0$ and its derivative there is a continuous linear isomorphism, its local inverse is $C^n$ at the image point.
- [`HasStrictDerivAt.to_localInverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/InverseFunctionTheorem/Deriv.lean#L50 "HasStrictDerivAt.to_localInverse") — Over a complete nontrivially normed field, a scalar function with a nonzero strict derivative has a local inverse whose strict derivative is its reciprocal.
