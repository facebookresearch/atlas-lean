# Coordinates of a vector in a Hilbert basis

Let $V$ be a real or complex inner product space over $\mathbb K$ and let $I$ be any index set. Let $b$ be a Hilbert basis in the sense of a linear isometric equivalence $U:V\to\ell^2(I,\mathbb K)$ onto the square-summable families. Write $b_i=U^{-1}(\delta_i)$, where $\delta_i$ has entry one at $i$ and zero elsewhere.

For every $x\in V$ and $i\in I$, with the inner product linear in its second variable,

$$
(Ux)_i=\langle b_i,x\rangle.
$$

## Sources

- Mathlib, [`HilbertBasis.repr_apply_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L413-L417 "HilbertBasis.repr_apply_apply"), with the [representation and basis vectors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L374-L390).
