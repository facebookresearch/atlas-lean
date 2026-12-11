# Two vanishing moments of the four-coefficient Daubechies wavelet

Take the Daubechies $D_4$ scaling function $\varphi$ on $\mathbb R$ with the refinement relation $\varphi(x)=\sum_k c_k\varphi(2x-k)$. Here $D_4$ refers to four coefficients, not four vanishing moments. In order of increasing $k$ they are

$$
(c_0,c_1,c_2,c_3)=\tfrac14(1+\sqrt3,\;3+\sqrt3,\;3-\sqrt3,\;1-\sqrt3),\qquad c_k=0\ \ (k\notin\{0,1,2,3\}).
$$

For the associated wavelet $\psi(x)=\sum_k(-1)^k c_{1-k}\varphi(2x-k)$, the zeroth and first moments vanish:

$$\int_{\mathbb R}\psi(x)\,dx=0,\qquad \int_{\mathbb R}x\psi(x)\,dx=0.$$

## Depends on

- [Multiresolution approximation of $L^2(\mathbb{R})$](../is-multiresolution-approximation.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): the scaling function has compact support. With $d_k=(-1)^k c_{1-k}$, substituting $y=2x-k$ in the finite sum reduces the two checks to $\sum_k d_k=0$ and $\sum_k k d_k=0$. Both follow by inserting the four listed coefficients.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=34), §7.6, (7.58), p. 180, and (7.62) with the four coefficients and the choice $p=2$, printed p. 181. Compact support of the scaling function is stated in the last paragraph of p. 181; the two finite-sum checks above spell out the stated moment property.

## Related topics

- [Signed reflection of refinement coefficients gives a detail function](signed-reflection-of-refinement-coefficients-gives-a-detail-function.md): the signed refinement formula in this normalization.
