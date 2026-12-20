# Recovering a derivative from a composite

Let $E,F,G$ be normed spaces over a nontrivially normed field. Let $g:E→F$ be continuous at $a$, let $f:F→G$ have Fréchet derivative $A$ at $g(a)$, and let $h:E→G$ have Fréchet derivative $H$ at $a$. Suppose $f(g(x))=h(x)$ throughout some neighbourhood of $a$. If $L:G→F$ is continuous linear and $L(A(v))=v$ for all $v∈F$, then $g$ has Fréchet derivative $L∘H$ at $a$.

## Idea

For example, an embedding into a product has a coordinate projection as a left inverse. Applying that projection recovers the missing first-order change even when the outer derivative is not onto.

## Statements

- [A left inverse for the outer derivative recovers the inner derivative](a-left-inverse-for-the-outer-derivative-recovers.md) (`HasFDerivAt.of_comp_of_leftInverse`)

## In Mathlib

- [`HasStrictDerivAt.of_local_left_inverse`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inverse.lean#L61 "HasStrictDerivAt.of_local_left_inverse") — Scalar inverse rule: if the inner map is continuous, its composite with the outer map is locally the identity, and the outer strict derivative is nonzero, the inner map has the reciprocal strict derivative.
