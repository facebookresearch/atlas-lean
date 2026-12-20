# Fréchet derivative of a composition

Let $K$ be a nontrivially normed field. Let $E,F$ be normed $K$-vector spaces and let $G$ be a topological $K$-vector space with continuous addition and scalar multiplication. Suppose $f:E\to F$ has Fréchet derivative $A$ at $x\in E$, and $g:F\to G$ has Fréchet derivative $B$ at $f(x)$. Then $g\circ f$ has Fréchet derivative $B\circ A$ at $x$.

## Sources

- [Mathlib, `HasFDerivAt.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L103-L105), for the stated formulation.
- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Theorem 8.3.7, p. 38, for the chain rule for maps between open Euclidean sets.
