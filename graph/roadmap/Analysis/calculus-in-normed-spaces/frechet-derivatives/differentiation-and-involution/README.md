# Differentiation and involution

Let $K$ be a nontrivially normed field whose involution is the identity. Let $F$ be a normed $K$-space with a continuous additive involution compatible with scalar multiplication. If $f:K→F$ has derivative $v$ at $x$, then $t↦f(t)^{\ast}$ has derivative $v^{\ast}$ at $x$.

## Idea

Fixing the scalars makes the involution linear. Applying it to the increment therefore applies it to the derivative vector as well.

## Statements

- [The derivative after applying an involution](the-derivative-after-applying-an-involution.md) (`HasDerivAt.star`)

## In Mathlib

- [Postcomposing a strict Fréchet derivative with the involution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Star.lean#L45 "HasStrictFDerivAt.star") (`FDeriv/Star`)
