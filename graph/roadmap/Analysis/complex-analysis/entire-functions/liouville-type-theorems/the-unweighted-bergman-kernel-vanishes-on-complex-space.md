# The unweighted Bergman kernel vanishes on complex space

For $n\ge 1$, let $A^2(\mathbb C^n)$ consist of the entire holomorphic functions $f:\mathbb C^n\to\mathbb C$ for which $\int_{\mathbb C^n}|f|^2\,dV<\infty$, where $dV$ is ordinary Lebesgue volume. Then $A^2(\mathbb C^n)=\{0\}$. Consequently the Bergman kernel of the whole space satisfies $K_{\mathbb C^n}(z,\bar\zeta)=0$ for every $z,\zeta\in\mathbb C^n$.

## Depends on

- [The volume Bergman space](../../analytic-function-spaces/bergman-kernels-on-complex-domains/square-integrable-holomorphic-functions.md)
- [The Bergman kernel and its conjugate-domain convention](../../analytic-function-spaces/bergman-kernels-on-complex-domains/kernel-convention.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is required on all of complex space.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use the square norm with unweighted volume. A point evaluation is on the holomorphic representative, not an arbitrary representative of a measure class.

## Proof depends on

- [Harmonicity of the real and imaginary parts of a holomorphic function](../../../potential-theory/harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md): with all other coordinates fixed, the real and imaginary parts of the entire function are harmonic on the remaining complex plane.
- [Mean-value property of harmonic functions, and its converse](../../../potential-theory/maximum-principle-for-harmonic-functions/harmonic-on-nhd-iff-forall-average-close.md): apply the planar disc mean to these two parts and combine them to recover the complex value at the center.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): iterate the disc averages in the coordinates. On a closed polydisc the function is continuous and integrable, so the product-volume average equals the value at the center.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): pair $f$ with the constant one on the radius-$R$ polydisc about $z$. Its volume is $(\pi R^2)^n$, hence $|f(z)|\le (\pi R^2)^{-n/2}\|f\|_{L^2(\mathbb C^n)}$. Every $R>0$ is allowed; the bound tends to zero.
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): the representing vector $k_z$ for evaluation at $z$ belongs to the zero space. Thus $K(z,\bar\zeta)=\overline{k_z(\zeta)}$ vanishes everywhere.

## Related topics

- [Bergman space $A^2$ of the unit disc](../../analytic-function-spaces/bergman-space/bergman.md): on the unit disc the integration region is bounded; the vanishing assertion is for the whole space and ordinary unweighted volume.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=163), v4.5 (December 9, 2026), §5.2, Example 5.2.4, printed p. 163. Triviality of the whole-space Bergman space is stated also in the paragraph after [Lemma 5.2.1, p. 161](https://www.jirka.org/scv/scv.pdf#page=161); its proof is posed in Exercise 5.2.2(a). The polydisc estimate used above appears in the proof of that lemma; the evaluation representer and the kernel convention are on p. 162.
