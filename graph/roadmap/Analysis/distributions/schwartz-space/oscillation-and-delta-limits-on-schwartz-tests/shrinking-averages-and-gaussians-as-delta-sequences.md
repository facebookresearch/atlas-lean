# Shrinking averages and normalized Gaussians as delta sequences

On $\mathbb R$, a Schwartz test is a smooth complex function $\varphi$ for which $\sup_x |x^k\varphi^{(j)}(x)|<\infty$ for every pair of nonnegative integers $k,j$. Let $\delta_0$ be evaluation at zero. The two sequences below both converge to $\delta_0$ as tempered distributions: for each Schwartz test $\varphi$,

$$
 \frac{n}{2}\int_{-1/n}^{1/n}\varphi(x)\,dx\longrightarrow\varphi(0),\qquad
 \sqrt{\frac{n}{2\pi}}\int_{\mathbb R}e^{-nx^2/2}\varphi(x)\,dx\longrightarrow\varphi(0).
$$

The first limit also holds for any continuous function $\varphi$ on $\mathbb R$.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous dual of a topological module](../../../../Topology/topological-modules/dual-space.md): tempered distributions are continuous complex-linear functionals on the Schwartz test space with its derivative-and-weight seminorms.
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): the deviation from the value at zero tends uniformly to zero on the shrinking intervals.
- [Gaussian integral](../../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md): each rescaled Gaussian has mass one.
- [The Gaussian is a Schwartz function](../gaussian-mem-schwartz.md): the Gaussian kernels are themselves rapidly decreasing tests after scaling.

## Expansion

Attach the approximate-identity limit for the concentrating Gaussian used in Example 11.21, p. 299.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=13), §11.4, Example 11.21 and (11.14), printed p. 299, using convergence (11.11), p. 298.
