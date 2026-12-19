# Dense span of the coordinate vectors of a Hilbert basis

Let $H$ be a real or complex inner product space over $\mathbb K$ and $I$ any index set. Suppose a Hilbert basis is given by a surjective linear isometry $U:H\to\ell^2(I,\mathbb K)$, where $\ell^2$ consists of square-summable families. For each $i\in I$, let $e_i$ be the family equal to one at $i$ and zero elsewhere, and set $b_i=U^{-1}e_i$.

Then the norm closure of the span of these vectors is all of $H$:

$$
\overline{\operatorname{span}_{\mathbb K}\{b_i:i\in I\}}=H.
$$

No countability condition is imposed on $I$. For $I=\varnothing$ the isometry forces $H=\{0\}$.

## Sources

- Mathlib, [density of the span](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L448-L459 "HilbertBasis.dense_span"), with the [isometric coordinate representation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L374-L378 "HilbertBasis") and the [basis vectors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/l2Space.lean#L388-L391).
