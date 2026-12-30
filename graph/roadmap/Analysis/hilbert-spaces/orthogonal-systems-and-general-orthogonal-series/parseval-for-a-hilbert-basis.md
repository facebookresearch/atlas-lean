# Parseval’s identity for a Hilbert basis

Let $(b_i)_{i \in I}$ be a Hilbert basis of a real or complex inner product space $E$,
indexed by a set $I$. Take the inner product to be linear in the second argument.
For all $x,y \in E$,

$$\sum_{i \in I} \langle x,b_i\rangle \langle b_i,y\rangle = \langle x,y\rangle,$$

with convergence over the finite subsets of $I$ ordered by inclusion.

## Sources

- Mathlib, [`HilbertBasis.hasSum_inner_mul_inner`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L461 "HilbertBasis.hasSum_inner_mul_inner").
