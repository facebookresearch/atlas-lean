# Spherical mean formulas for wave propagators in odd dimensions

Let $n=2k+1$ for an integer $k\ge1$, write $a_n$ for the area of the unit sphere in $\mathbb R^n$, and put $c_n=\sqrt{\pi/2}\,a_n/(2\pi)^{n/2}$. For $t\ne0$ let $D=t^{-1}\partial_t$. For $h\in L^2(\mathbb R^n)$ the spherical mean $M_t h$ gives both wave propagators:

$$
\begin{aligned}
 S(t)h &= c_n D^{k-1}\big(t^{2k-1}M_t h\big),\\
 C(t)h &= c_n\,\partial_t D^{k-1}\big(t^{2k-1}M_t h\big).
\end{aligned}
$$

The power $D^0$ means the identity. At $t=0$ the sine propagator is zero and the cosine propagator is the identity.

## Depends on

- [Sine and cosine propagators for the free wave equation](sine-and-cosine-wave-propagators.md)
- [Spherical mean](spherical-mean.md)
- [Unit sphere in Euclidean space](../../../../../Topology/manifolds-geometric-topology/annulus-theorem/sph.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the identities and time derivatives are in $L^2$.

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../../../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)
- [Fundamental solution of the heat equation](../../../parabolic-equations/heat-equation/heat-kernel.md)
- [Gaussian time average of the cosine propagator](gaussian-time-average-of-the-cosine-propagator.md): the positive-time formula in scalar pairings.
- [Translation, modulation, and time-frequency shift operators](../../../../harmonic-analysis/time-frequency-representations/time-frequency-shift-operators.md): strong continuity and norm preservation of translations.
- [Cauchy–Schwarz inequality](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): a uniform bound on the continuous test functions $y\mapsto\langle h(\cdot+y),g\rangle$ for fixed $g\in L^2(\mathbb R^n)$.
- [Invariance of the Bochner integral under $y\mapsto x-y$](../../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/integral-sub-left-eq-self.md): centering the heat kernel at the origin and reflecting the displacement.
- [Polar decomposition of an additive Haar measure](../../../../harmonic-analysis/real-variable-methods/polar-coordinates-for-additive-haar-measure.md): polar coordinates for the spatial heat integral.
- [Total mass of the sphere measure of a Haar measure](../../../../../MeasureTheory/haar-measure/total-mass-of-the-sphere-measure-of-a-haar-measure.md): the normalization $a_n$ of the angular integral.
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): integration over directions before radii.
- [Dominated convergence](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity of $M_t h$ and $C(t)h$ and differentiation of the sine multiplier in $L^2$.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): for the time primitive of $C(t)h$ and the weighted primitive $(JF)(t)=\int_0^t rF(r)\,dr$ of a continuous $L^2$-valued function $F$.
- [Passing a continuous linear map through a Bochner integral](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/continuous-linear-maps-commute-with-integration/passing-a-continuous-linear-map-through-a-bochne.md): scalar pairings with $L^2$ vectors.
- [The interval integral of the product rule](../../../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md): integration by parts against the Gaussian on finite intervals.
- [Integrability of Gaussian moments of bounded data](../../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md): polynomial weights on the positive ray.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): $u=t^2$ for $t>0$.
- [Uniqueness from a one-sided Laplace transform on a real ray](../../../../harmonic-analysis/integral-transforms/uniqueness-of-laplace-and-mellin-transforms/uniqueness-on-a-real-laplace-ray.md): applied to the continuous, polynomially bounded scalar pairings of $J^{k-1}(S(\cdot)h)(\sqrt u)$ and $c_n u^{k-1/2}M_{\sqrt u}h$ for $u\ge 0$, taking real and imaginary parts separately.
- [Vectors with the same inner product against every vector are equal](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/inner-product-nondegenerate.md): recovery of the $L^2$ identities from the pairings.

## Sources

- Margit Rösler, [*A positive radial product formula for the Dunkl kernel*](https://doi.org/10.1090/S0002-9947-03-03235-5), Transactions of the American Mathematical Society 355 (2003), 2413–2438. For the radial integration step only, see arXiv:math/0210137v1, §6, Proposition 6.2, (6.2), p. 19 (spherical averages of bounded continuous test functions), and Examples 6.8(1), p. 22 (Gaussian measure and its radial density). The multiplicity is zero: see §1, pp. 3–4, for the spherical mean and §2.1, p. 6, after (2.5), for ordinary translation.
- B. K. Driver, [*Analysis Tools with Applications*, Part 2](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=206), UCSD lecture notes, June 9, 2003, §47.6.1, Theorem 47.12 and its derivation, pp. 984–986; (47.3)–(47.4), p. 973 (values at zero).
- Bruce K. Driver, *Analysis Tools with Applications*, Part 2, UC San Diego lecture notes, June 9, 2003, §47.6.1 and Theorem 47.12 (not read; unverified).
