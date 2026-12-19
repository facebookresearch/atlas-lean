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

## Expansion

Attach a justification of the two vanishing moments asserted for the four-coefficient choice following (7.62), §7.6, p. 181. The refinement relation alone does not determine $\varphi$, so a good expansion first links a page for the $D_4$ scaling function itself, the function the source associates with these coefficients on printed p. 181, with its existence, integrability and compact support as the source gives them. The two moments can then be computed with the substitution $y=2x-k$ and the finite identities $\sum_k(-1)^kc_{1-k}=0$ and $\sum_k k(-1)^kc_{1-k}=0$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=34), §7.6, (7.58), p. 180, and (7.62) with the four coefficients and the choice $p=2$, printed p. 181. The text states that this choice has two vanishing moments; it does not work out the moment calculation there.

## Related topics

- [Signed reflection of refinement coefficients gives a detail function](signed-reflection-of-refinement-coefficients-gives-a-detail-function.md): the signed refinement formula in this normalization.
