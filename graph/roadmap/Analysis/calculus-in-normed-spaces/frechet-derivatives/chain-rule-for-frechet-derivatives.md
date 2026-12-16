# Chain rule for Fréchet derivatives

Let $\mathbb K$ be a nontrivially normed field, let $E$ and $F$ be normed spaces over $\mathbb K$, and let $G$ be a $\mathbb K$-module with a topology in which addition is continuous, for instance a normed space over $\mathbb K$. Let $f:E\to F$ have Fréchet derivative $f'$, a continuous linear map $E\to F$, at $x\in E$, and let $g:F\to G$ have Fréchet derivative $g'$, a continuous linear map $F\to G$, at $f(x)$. Then $g\circ f$ has Fréchet derivative $g'\circ f'$ at $x$.

## Sources

- [Mathlib, `HasFDerivAt.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L103 "HasFDerivAt.comp").
