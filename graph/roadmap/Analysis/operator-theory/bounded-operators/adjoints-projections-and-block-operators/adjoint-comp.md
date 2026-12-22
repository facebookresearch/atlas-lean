# Adjoint of a composition of bounded operators

Let $E,F,G$ be Hilbert spaces over the same field $\mathbb{R}$ or $\mathbb{C}$, and let $B:E\to F$ and $A:F\to G$ be bounded linear maps. Writing $*$ for the [adjoint](hilbert-adjoint-operator.md), one has

$$
(A\circ B)^*=B^*\circ A^*.
$$

## Sources

- Mathlib, [`ContinuousLinearMap.adjoint_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L132-L138).
