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

Here weak convergence means convergence against every continuous function on the circle.

## Depends on

- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md): our $c_n$ uses the negative exponent, i.e. index $-n$ in the positive-exponent convention of the linked definition. The circle atoms form a countable set: for each positive threshold only finitely many have mass above it. Their squared masses sum to at most $\nu(\mathbb T)^2$.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): insert the two coefficient integrals into the weighted sum. For $0<r<1$ geometric absolute convergence allows termwise integration, giving the product-measure integral of $\overline\zeta^{\,k}(1-r^2)/(1-r^2\overline\zeta\eta)$ in $(\zeta,\eta)$. Its modulus is at most one. Off the diagonal it tends to zero, while on the diagonal it equals $\overline\zeta^{\,k}$. Dominated convergence and integration first in $\eta$ leave $\int\overline\zeta^{\,k}\nu(\{\zeta\})\,d\nu(\zeta)$, precisely the sum on the right.
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md): the geometric expansion gives $G(re^{i\theta})=\sum_{n\ge0}r^nc_ne^{in\theta}$, absolutely and uniformly for fixed $r<1$. Expand the squared modulus and integrate against $e^{-ik\theta}$: angular integration kills every term except those with index difference $k$, giving $r^k$ times the shifted sum with its factor $1-r^2$. This extra factor $r^k$ tends to one. Negative-index limits follow by conjugation. At $k=0$ the bound on the product-measure integral bounds every approximating mass by $\nu(\mathbb T)^2$. Fejér uniform approximation of a continuous test by trigonometric polynomials now extends convergence of these coefficients to weak convergence, and also shows that they determine the limit measure uniquely. At each point of positive limit mass, taking its square root recovers the original atomic mass.

## Related topics

- [Wiener's atom-detection formula](wiener-atom-detection.md): is a scalar Cesàro limit at zero lag for a probability measure; it does not state the shifted Abel or weak boundary limits.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.19, (3.92)–(3.93), printed p. 120, for the disk Herglotz representation and the total mass of its representing measure. The transform $G$ here is normalized by the identity $(\zeta+z)/(\zeta-z)=2/(1-z\overline\zeta)-1$ on the unit circle. The shifted Abel limits and the weak convergence of the squared-modulus measures are deductions here, not conclusions of the representation theorem.
