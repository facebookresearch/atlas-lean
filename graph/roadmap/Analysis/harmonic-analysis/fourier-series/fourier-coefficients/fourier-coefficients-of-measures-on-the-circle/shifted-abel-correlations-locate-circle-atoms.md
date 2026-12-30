# Shifted Abel correlations recover the atoms of a circle measure

Let $\nu$ be a finite positive measure on the unit circle $\mathbb T$. Write $c_n=\int_{\mathbb T}\overline\zeta^{\,n}\,d\nu(\zeta)$ for $n\ge0$. For every integer $k\ge0$ the shifted correlations have the limit

$$
 \lim_{r\uparrow1}(1-r^2)\sum_{n=0}^\infty r^{2n}c_{n+k}\overline{c_n}
 =\sum_{\zeta\in\mathbb T}\nu(\{\zeta\})^2\overline\zeta^{\,k}.
$$

Thus the lags determine the locations and masses of all atoms, not only the sum of their squared masses. Equivalently, let $G(z)=\int_{\mathbb T}(1-z\overline\zeta)^{-1}\,d\nu(\zeta)$ for $|z|<1$. As $r\uparrow1$, the measures

$$
 (1-r^2)|G(re^{i\theta})|^2\frac{d\theta}{2\pi}
 \quad\text{converge weakly to}\quad
 \sum_{\zeta\in\mathbb T}\nu(\{\zeta\})^2\delta_\zeta.
$$

Here weak convergence means convergence against every continuous function on the circle, and the sums run over the at most countably many atoms of $\nu$.

## Depends on

- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)

## Proof depends on

- [Total mass of the point atoms](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/total-mass-of-the-point-atoms.md), to make the squared point masses a finite measure.
- [Uniform convergence of the complex geometric series on closed subdiscs](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/uniform-convergence-of-the-complex-geometric-series.md), to sum the correlation kernel at fixed radius.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the normalized geometric kernel has modulus at most one and converges to the diagonal indicator.
- [Fourier coefficients of the radial Cauchy energy](fourier-coefficients-of-the-radial-cauchy-energy.md), to relate each lag to a boundary Fourier coefficient.
- [Fourier coefficients determine a finite complex circle measure](uniqueness-of-complex-circle-measures-from-fourier-coefficients.md), to recover the squared masses from nonnegative lags.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Related topics

- [Wiener's atom-detection formula](wiener-atom-detection.md): is a scalar Cesàro limit at zero lag for a probability measure; it does not state the shifted Abel or weak boundary limits.

## Expansion

Check the diagonal integral for a measure with both point and diffuse parts. Pass
from each fixed lag to continuous tests using the uniform bound on total masses,
not just pointwise convergence of coefficients. Compare the zero-lag normalization
with Schulte's Theorem 3.9(4).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.19, (3.92)–(3.93), printed p. 120, for the disk Herglotz representation of a circle measure, the convention against which $G$ is normalized by the identity $(\zeta+z)/(\zeta-z)=2/(1-z\overline\zeta)-1$ on the unit circle.

- E. Schulte, *On Wiener’s lemma for locally compact abelian groups*, J. Math. Anal. Appl. 498 (2021), 124968; arXiv:2005.05212v1, Theorem 3.9(4) and Definitions 2.1 and 3.1. On the circle the normalized one-sided Abel weights give the zero-lag limit for the squared Fourier coefficients.

The shifted-lag limits, reconstruction of the atoms from them, and the weak-limit formulation are derived here.
