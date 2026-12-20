# Shrinking averages and normalized Gaussians as delta sequences

On $\mathbb R$, a Schwartz test is a smooth complex function $\varphi$ for which $\sup_x |x^k\varphi^{(j)}(x)|<\infty$ for every pair of nonnegative integers $k,j$. Let $\delta_0$ be evaluation at zero. The two sequences below both converge to $\delta_0$ as tempered distributions: for each Schwartz test $\varphi$,

$$
 \frac{n}{2}\int_{-1/n}^{1/n}\varphi(x)\,dx\longrightarrow\varphi(0),\qquad
 \sqrt{\frac{n}{2\pi}}\int_{\mathbb R}e^{-nx^2/2}\varphi(x)\,dx\longrightarrow\varphi(0).
$$

The first limit also holds for any continuous function $\varphi$ on $\mathbb R$.

## Depends on

- [Delta distribution](../../tempered-distributions/definitions-and-examples/delta-distribution.md)
- [Regular tempered distributions of polynomially weighted integrable functions](../../tempered-distributions/definitions-and-examples/regular-tempered-distribution.md)
- [Tempered distribution](../../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Schwartz functions and their seminorm topology](../../tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md): tempered distributions are continuous complex-linear functionals on the Schwartz test space with its derivative-and-weight seminorms.
- [Weak-star topology on the continuous dual](../../../../Topology/topological-modules/weak-star-topology.md): convergence here means convergence of the complex pairings on each fixed test, not convergence in a dual norm.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the deviation from the value at zero tends uniformly to zero on the shrinking intervals.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): each rescaled Gaussian has mass one.
- [Initial trace of the time-scaled heat solution](../../../partial-differential-equations/parabolic-equations/heat-equation/heat-kernel-initial-value-construction-in-one-di/heat-solution-tendsto-zero-scaled.md): take unit diffusivity, observation point zero and heat time $1/(2n)$. The heat kernel is exactly $\sqrt{n/(2\pi)}e^{-nx^2/2}$; apply the real initial-trace result to the real and imaginary parts of the bounded continuous Schwartz test.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=13), §11.4, Example 11.21 and (11.14), printed p. 299, using convergence (11.11), p. 298.
