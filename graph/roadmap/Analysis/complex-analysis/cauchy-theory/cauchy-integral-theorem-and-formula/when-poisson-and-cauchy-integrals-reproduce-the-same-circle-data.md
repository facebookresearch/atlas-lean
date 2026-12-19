# When the Poisson and Cauchy integrals of circle data agree

Let $D$ be an open disc of positive radius and let $f:\partial D\to\mathbb C$ be continuous. Write $P[f]$ for the Poisson integral, taken separately on real and imaginary parts, and let

$$C[f](z)=\frac{1}{2\pi i}\int_{\partial D}\frac{f(\zeta)}{\zeta-z}\,d\zeta\qquad(z\in D),$$

with counterclockwise orientation. These two functions agree throughout $D$ if and only if $f$ is the boundary restriction of a function continuous on $\overline D$ and holomorphic on $D$. In that case both integrals reproduce that function in the disc.

On the unit circle, for instance, $f(\zeta)=\zeta+\bar\zeta$ gives $P[f](z)=z+\bar z$ but $C[f](z)=z$.

## Depends on

- [Poisson Integral](../../../potential-theory/poisson-integral-formula-on-a-disc/poisson-integral.md): apply the real Poisson integral to each component of the complex boundary values.
- [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): take the positively oriented circle and divide the contour integral by $2\pi i$.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): continuity of the extending function includes the boundary; complex differentiability is only required in the interior.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the putative extension has a complex derivative at each interior point.

## Proof depends on

- [Dirichlet problem on a disc](../../../potential-theory/poisson-integral-formula-on-a-disc/dirichlet-problem-poisson-extension.md): the Poisson extension is harmonic in the disc and continuous on its closure with the prescribed boundary values, component by component.
- [Harmonicity of the real and imaginary parts of a holomorphic function](../../../potential-theory/harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md): the real and imaginary parts of a holomorphic extension are harmonic.
- [Uniqueness for the Dirichlet problem for Poisson's equation](../../../potential-theory/maximum-principle-for-harmonic-functions/eq-on-closure-of-neg-laplacian-eq.md): uniqueness with fixed boundary values identifies the Poisson extension with these two components.
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): Cauchy’s formula reproduces the holomorphic extension on interior circles about the center.
- [ML estimate for contour integrals](../contour-integrals-and-antiderivatives/norm-contour-integral-le.md): let those circles expand to the boundary. For a fixed interior point the denominator stays away from zero, and uniform continuity on the closed disc gives uniform convergence of the parametrized integrands.
- [First derivative of a Cauchy-type integral](../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): the Cauchy transform is holomorphic inside the disc for any continuous density. Hence if it equals the Poisson integral there, the latter is a holomorphic function with the required continuous trace.
- [Integral of a Fourier character](../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md): for the example, the mean of each nonconstant Fourier character is zero. In the Cauchy integral expand $(1-z/\zeta)^{-1}$ as a geometric series, uniformly on $|\zeta|=1$ for fixed $|z|<1$. The constant mode of $(\zeta+\zeta^{-1})/(1-z/\zeta)$ is $z$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=175), v1.10 (November 5, 2026), §7.2, paragraph and example immediately before (7.1), printed p. 175; [Corollary 7.2.4, p. 174](https://www.jirka.org/ca/ca.pdf#page=174), for the Poisson extension, and [§3.4, Corollary 3.4.3, pp. 82–83](https://www.jirka.org/ca/ca.pdf#page=82), for holomorphy of the Cauchy transform.
- Pinned Mathlib: [Cauchy’s formula assuming only continuity up to the circle and holomorphy inside](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CauchyIntegral.lean#L569-L576).
