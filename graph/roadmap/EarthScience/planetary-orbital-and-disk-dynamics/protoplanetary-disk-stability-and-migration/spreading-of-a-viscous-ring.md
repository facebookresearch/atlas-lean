# Green function for a spreading viscous ring

In the Keplerian thin-disk equation take constant kinematic viscosity $\nu>0$. A ring of mass $m>0$ is initially concentrated at radius $R_0>0$. Put $x=R/R_0$ and $\tau=12\nu t/R_0^2$. For $R,t>0$ the surface density

$$
\Sigma(R,t)=\frac{m}{\pi R_0^2}\frac{x^{-1/4}}{\tau}
\exp\!\left(-\frac{1+x^2}{\tau}\right)
I_{1/4}\!\left(\frac{2x}{\tau}\right)
$$

is a classical solution of

$$
\partial_t\Sigma=\frac{3\nu}{R}\,\partial_R\!\left[
\sqrt R\,\partial_R(\sqrt R\,\Sigma)\right].
$$

Here $I_{1/4}$ is the modified Bessel function of the first kind. The zero-torque condition is $\lim_{R\downarrow0}\sqrt R\,\Sigma(R,t)=0$ at each $t>0$. The initial ring means that for every continuous real function $f$ compactly supported in $(0,\infty)$,

$$
\lim_{t\downarrow0}\int_0^\infty f(R)\,2\pi R\Sigma(R,t)\,dR=m f(R_0).
$$

## Depends on

- [Viscous evolution for a fixed rotation law](diffusion-for-a-fixed-rotation-law.md)
- [Lynden-Bell–Pringle self-similar viscous disk spreading theorem](lynden-bell-pringle-viscous-disk-spreading.md)
- [Modified Bessel series for nonnegative real order](../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-real-orders.md)
- [Point mass on a measurable set](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Modified Bessel equation and normalization at zero](../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-equation.md)
- [Growth of the modified Bessel function at fixed order](../../../Analysis/special-functions/elementary-transcendental-functions/modified-bessel-functions-of-the-first-kind/modified-bessel-i-fixed-order-growth.md)
- [Gaussian integral](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §III.A.1, (108), (111)–(114), p. 15; §III.A.4, (133), (137)–(139), (147)–(153), pp. 17–18; $R_0=r_0$][armitage2022diskv1].

[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
