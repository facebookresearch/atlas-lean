# The Hilbert basis built from a dense orthonormal family retains its vectors

Let $H$ be a Hilbert space over $\mathbb K=\mathbb R$ or $\mathbb C$, and let $I$ be any index set. Suppose $v:I\to H$ is an orthonormal family, meaning each $v_i$ has norm one and $\langle v_i,v_j\rangle=0$ for $i\ne j$. Assume that the closure of its linear span is all of $H$.

Form the Hilbert basis $b$ by `HilbertBasis.mk` from this orthonormality and dense span. Regard $b$ as a family by taking the inverse images of the coordinate unit vectors under its representation $H\to\ell^2(I,\mathbb K)$. Then $b=v$ as functions on $I$: the vector at every index $i$ is $v_i$.

## Sources

- Mathlib, [`HilbertBasis.coe_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L546-L550 "HilbertBasis.coe_mk"), with the [basis construction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L531-L539) and the [family of basis vectors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L374-L390).
