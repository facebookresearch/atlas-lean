# Fréchet differentiability at a point

Let $K$ be a nontrivially normed field, and let $E,F$ be $K$-modules with abelian additive groups and given topologies. A function $f:E\to F$ is differentiable at $x\in E$ if there exists a continuous $K$-linear map $A:E\to F$ that is a [Fréchet derivative at a point](../derivative-at-a-point.md) of $f$ at $x$. In the remainder condition defining such a derivative, $x$ stays fixed as the other point tends to $x$.

## Sources

- [Mathlib, `DifferentiableAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Defs.lean#L144-L145), for the stated formulation.
- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Definition 8.3.1, p. 35, for the real Euclidean definition on an open domain.
