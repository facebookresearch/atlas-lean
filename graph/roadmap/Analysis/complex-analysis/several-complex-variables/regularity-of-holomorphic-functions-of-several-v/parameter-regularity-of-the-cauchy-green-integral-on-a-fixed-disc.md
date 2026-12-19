# Parameter regularity of the Cauchy–Green integral on a fixed disc

Let $D\subset\mathbb C$ be an open disc of finite positive radius, and let $W\subset\mathbb C^d$ be open. Suppose the complex-valued density $g(p,\zeta)$ is smooth in real coordinates on a neighborhood of $W\times\overline D$. For $p\in W$ and $z\in D$, put

$$u(p,z)=\frac{1}{\pi}\int_D\frac{g(p,\zeta)}{z-\zeta}\,dA(\zeta),$$

where $dA$ is ordinary planar area. Then $u$ is jointly smooth in the real coordinates of $(p,z)$. If $g$ is holomorphic in a block of parameter coordinates with all other coordinates fixed, $u$ is holomorphic in that same block. No vanishing of $g$ near $\partial D$ is assumed, and smoothness is asserted only for interior $z$.

## Depends on

- [Cauchy Green Transform](../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/cauchy-green-transform.md): this is the transform of a density integrated on the disc. Setting the density to zero outside the disc identifies the integral but need not give a smooth function.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness is real differentiability of every order, jointly in the parameters and the evaluation variable.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy in a block means that the differential restricted to those complex directions is complex linear.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the area integral runs over a fixed disc, independent of both the parameter and the evaluation point.

## Proof depends on

- [Locally Integrable cauchy Green Kernel](../../cauchy-theory/cauchy-green-transform-and-the-d-bar-equation/locally-integrable-cauchy-green-kernel.md): fix an interior $z_0$. The reciprocal is locally integrable in planar area. Since $g(p,\cdot)$ is bounded on $\overline D$ for fixed $p$, the integral is absolutely convergent even at $\zeta=z$.
- [Smooth cutoffs on `ℝⁿ`](../../../../Probability/stochastic-calculus/fokker-planck-equation/exists-cutoff.md): translate and rescale a fixed smooth cutoff in $\mathbb R^2$ that equals one near zero and has compact support. Its rescaling $\chi$ can have support inside $D$ and be one throughout a neighborhood of $z_0$. Split the density into $\chi g$ and $(1-\chi)g$.
- [Smooth dependence of the Cauchy–Green transform on parameters](../wirtinger-derivatives-and-the-cauchy-green-trans/cont-diff-on-cauchy-green-transform-para.md): extend **only** $\chi g$ by zero. It is smooth and has a common compact support in the integration plane for all parameters. The whole-plane parameter theorem gives joint smoothness for its transform.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): shrink the evaluation neighborhood about $z_0$ so that its distance from the support of $1-\chi$ is positive. There the remaining integrand is zero near the diagonal, and elsewhere its denominator is separated from zero. On any compact parameter neighborhood inside $W$, all derivatives of any fixed order of this integrand are bounded uniformly for $\zeta\in D$. A constant is integrable on $D$, so repeated differentiation under this fixed integral gives smoothness of the remaining term.
- [Bar Deriv Along](../wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md): for fixed $z$, differentiation in a parameter direction alone acts on $g$, not on $(z-\zeta)^{-1}$. This follows under the integral from the same dominated-derivative theorem: on a compact parameter neighborhood the first derivative of $g$ is bounded on its product with $\overline D$, giving the integrable bound $C/|z-\zeta|$. Hence the barred derivatives of $u$ in the stated block are zero when those of $g$ are zero. The real differential, already known to exist, then commutes with multiplication by $i$ on the block.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=141), v4.5 (December 9, 2026), §4.4, Lemma 4.4.6 and the paragraph immediately after it on printed p. 141 (smooth and holomorphic parameter dependence); proof of [Lemma 4.4.7, p. 143](https://www.jirka.org/scv/scv.pdf#page=143), where the integration disc has intermediate radius and the later variables are holomorphic parameters. The cutoff separates the moving singularity from the fixed integration boundary in the proof above.
