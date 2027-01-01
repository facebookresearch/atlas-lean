# Naturality of currying in the first tensor factor

Let $A$ and $B$ be objects of a monoidal category $\mathcal C$ with chosen adjunctions $A\otimes-\dashv [A,-]$ and $B\otimes-\dashv [B,-]$. Write $\widehat g:X\to[A,Y]$ for the transpose of $g:A\otimes X\to Y$, and use the same notation for $B$.

For $a:B\to A$, let $[a,Y]:[A,Y]\to[B,Y]$ be the component at $Y$ of the right mate of $a\otimes-$. For every pair of objects $X,Y$ and every $g:A\otimes X\to Y$,

$$
[a,Y]\circ\widehat g=\widehat{g\circ(a\otimes 1_X)}.
$$

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CategoryTheory.MonoidalClosed.curry_pre_app](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L255 "CategoryTheory.MonoidalClosed.curry_pre_app").
