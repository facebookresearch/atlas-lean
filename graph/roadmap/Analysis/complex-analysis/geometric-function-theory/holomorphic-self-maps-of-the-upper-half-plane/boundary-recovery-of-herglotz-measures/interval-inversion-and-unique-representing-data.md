# Interval inversion and unique representing data

Let $s<t$ be finite real endpoints. The measure at height $y$ recovers the following interval mass:

$$\lim_{y\downarrow0}\nu_y((s,t))=\mu((s,t))+\tfrac12\mu(\{s\})+\tfrac12\mu(\{t\}).$$

The representing measure is unique. Once it is recovered, the two real constants in the representation are determined by

$$a=\operatorname{Re}F(i),\qquad b=\operatorname{Im}F(i)-\int_{\mathbb R}\frac{d\mu(w)}{1+w^2}.$$

The endpoints need not be continuity points of the measure.

## Depends on

- [Measures from the imaginary part at positive height](measures-from-the-imaginary-part-at-positive-height.md)

## Proof depends on

- [Interval mass of the Poisson kernel at small height](interval-mass-of-the-poisson-kernel-at-small-height.md)
- [Boundary height test for a point mass](boundary-height-test-for-a-point-mass.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): interchange the nonnegative Poisson kernel integrals; the linear term contributes $by(t-s)/\pi$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): near the bounded interval use $K_y\le1$; in the tails $K_y(w)$ is bounded by a constant times $(1+w^2)^{-1}$ uniformly for $0<y\le1$.
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md): using the endpoint masses recovers every bounded half-open interval; apply finite-measure uniqueness on bounded restrictions and exhaust the line.

## Related topics

- [Stieltjes inversion formula](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md): the finite-measure case on intervals whose endpoints are not atoms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=135), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Theorem 3.23, (3.104)–(3.105), pp. 123–124, with (3.94)–(3.96), p. 121.
