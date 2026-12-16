# Signed reflection of refinement coefficients gives a detail function

Let $(V_j)_{j\in\mathbb Z}$ be a multiresolution approximation of $L^2(\mathbb R)$. Let $\varphi\in L^1(\mathbb R)\cap L^2(\mathbb R)$ be a scaling function whose integer translates form an orthonormal basis of the approximation space $V_0$. Suppose its two-scale relation is

$$\varphi(x)=\sum_{k\in\mathbb Z}c_k\varphi(2x-k)$$

with real coefficients, only finitely many of them nonzero. In the next approximation space $V_1$, define

$$\psi(x)=\sum_{k\in\mathbb Z}(-1)^k c_{1-k}\,\varphi(2x-k).$$

This function is in the detail space $W_0=V_1\cap V_0^\perp$: in particular it is orthogonal to every $\varphi(\cdot-j)$, $j\in\mathbb Z$.

## Depends on

- [Multiresolution approximation of $L^2(\mathbb{R})$](../is-multiresolution-approximation.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Scaling function of a multiresolution approximation](../exists-scaling-function.md): the scaled translates at level one span $V_1$. Their orthonormality after multiplication by $\sqrt 2$ reduces $\langle\varphi(\cdot-j),\psi\rangle$ to $\tfrac12\sum_k(-1)^k c_{k-2j}c_{1-k}$. The involution $k\mapsto 1+2j-k$ exchanges the coefficient factors and reverses parity, so the sum is zero.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=33), §7.6, the definition of the detail spaces following (7.55), p. 179, and (7.57)–(7.58) and the cancellation immediately below (7.58), p. 180.

## Related topics

- [Mirror high-pass filter](../../conjugate-mirror-filters/mirror-filter.md): the finite cyclic filter has a different sign convention and allows complex coefficients.
- [Wavelet orthonormal basis of a multiresolution approximation](../exists-wavelet-hilbert-basis.md): an existence result for a wavelet basis, not a formula for this finite mask.
