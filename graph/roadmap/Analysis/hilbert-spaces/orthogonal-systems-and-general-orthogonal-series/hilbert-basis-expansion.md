# Expansion in a Hilbert basis

Let $E$ be an inner product space over $\mathbb K = \mathbb R$ or $\mathbb C$.
Let $U : E \to \ell^2(I,\mathbb K)$ be the linear isometric isomorphism defining a Hilbert
basis indexed by a set $I$. Write $b_i = U^{-1}(e_i)$, where $e_i$ is the $i$th coordinate
unit vector. For every $x \in E$,

$$\sum_{i \in I} (Ux)_i b_i = x,$$

with convergence in norm over the finite subsets of $I$ ordered by inclusion.

## Sources

- Mathlib, [`HilbertBasis.hasSum_repr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L445 "HilbertBasis.hasSum_repr").
