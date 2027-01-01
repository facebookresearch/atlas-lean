# Fourier coefficients of the radial Cauchy energy

Let $\nu$ be a finite positive Borel measure on the unit circle $\mathbb T$. Set
$c_n=\int_{\mathbb T}\overline\zeta^{\,n}\,d\nu(\zeta)$ for $n\ge0$ and
$G(z)=\int_{\mathbb T}(1-z\overline\zeta)^{-1}\,d\nu(\zeta)$ for $|z|<1$.
For $0<r<1$ put

$$
d\mu_r(e^{i\theta})=(1-r^2)|G(re^{i\theta})|^2\frac{d\theta}{2\pi}.
$$

For every integer $k\ge0$,

$$
\int_{\mathbb T}\overline\zeta^{\,k}\,d\mu_r(\zeta)
=r^k(1-r^2)\sum_{n=0}^\infty r^{2n}c_{n+k}\overline{c_n}.
$$

The series converges absolutely and $\mu_r(\mathbb T)\le\nu(\mathbb T)^2$.

## Depends on

- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Proof depends on

- [Uniform convergence of the complex geometric series on closed subdiscs](../../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/uniform-convergence-of-the-complex-geometric-series.md)
- [Integral of a Fourier character](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/integral-fourier.md)

## Expansion

Bound the double series at fixed $r$ before integrating. Check the extra factor $r^k$
from the surviving pairs and take $k=0$ to get a bound uniform in $r$.

## Sources

Derived from the geometric series and character orthogonality for normalized circle measure.
