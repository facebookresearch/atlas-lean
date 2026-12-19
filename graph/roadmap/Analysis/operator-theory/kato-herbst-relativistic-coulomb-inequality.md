# Kato–Herbst sharp relativistic Coulomb inequality

In three dimensions the expectation of $\sqrt{-\Delta}$ dominates $\frac2\pi$ times the expectation of $1/|x|$, and $\frac2\pi$ is the largest constant for which this holds.

Setting. For $u\in C_c^\infty(\mathbb R^3)$ let $\hat u(\xi)=(2\pi)^{-3/2}\int_{\mathbb R^3}u(x)e^{-i\xi\cdot x}\,dx$ be its unitary Fourier transform, so that $\int_{\mathbb R^3}|\xi||\hat u(\xi)|^2\,d\xi=\langle u,\sqrt{-\Delta}\,u\rangle$.

Theorem.

1. For every $u\in C_c^\infty(\mathbb R^3)$,

    $$\frac2\pi\int_{\mathbb R^3}\frac{|u(x)|^2}{|x|}\,dx\ \le\ \int_{\mathbb R^3}|\xi|\,|\hat u(\xi)|^2\,d\xi.$$

2. The constant is sharp: for every $\lambda > \frac2\pi$ there is $u\in C_c^\infty(\mathbb R^3)$ with $\int|\xi||\hat u(\xi)|^2\,d\xi < \lambda\int|u(x)|^2|x|^{-1}\,dx$.

## Context

Graduate/research. This is the case $s=\frac12$, $d=3$ of the fractional Hardy inequality $\int_{\mathbb R^d}|x|^{-2s}|u|^2\le C_{s,d}^{-1}\int_{\mathbb R^d}|\xi|^{2s}|\hat u|^2$, $0 < 2s < d$, whose sharp constant $C_{s,d}=2^{2s}\Gamma^2((d+2s)/4)/\Gamma^2((d-2s)/4)$ was found independently by Herbst and by Yafaev (Frank, Lieb and Seiringer, §2.1, Eqs. (2.1) and (2.2)); for $s=\frac12$, $d=3$ it equals $2\Gamma(1)^2/\Gamma(\frac12)^2=\frac2\pi$. Frank, Lieb and Seiringer also record that the sharp constant is not attained among functions for which both sides are finite. Herbst computed the norm of $|x|^{-\alpha}|p|^{-\alpha}$ explicitly in his study of the spectral theory of $(p^2+m^2)^{1/2}-Ze^2/r$. Scaling both sides shows that the form $\sqrt{-\Delta}-\lambda/|x|$ is nonnegative for $\lambda\le\frac2\pi$ and unbounded below for $\lambda > \frac2\pi$; this is the critical nuclear charge in [relativistic stability of matter](../../Physics/quantum-mechanics/stability-of-matter-and-coulomb-spectra/lieb-yau-relativistic-stability-of-matter.md).

## Depends on

None.

## Proof depends on

None.

## Expansion

Frank, Lieb and Seiringer prove the fractional Hardy inequality through a ground state representation: for $0 < s < \min\{1,d/2\}$ they write the quadratic form of $(-\Delta)^s-C_{s,d}|x|^{-2s}$ as a manifestly nonnegative double integral of $|v(x)-v(y)|^2$ with $u=|x|^{-(d-2s)/2}v$ (their Proposition 4.1 and Remark 4.2); sharpness follows from trial functions approximating $|x|^{-(d-2s)/2}$. Missing prerequisites: the fractional Laplacian $(-\Delta)^s$ as a Fourier multiplier and its quadratic form on $H^s(\mathbb R^d)$, and the ground state representation.

## Sources

- Ira W. Herbst, *Spectral theory of the operator $(p^2+m^2)^{1/2}-Ze^2/r$*, Communications in Mathematical Physics 53 (1977), no. 3, 285–294; the abstract states that the norm of the operator $|x|^{-\alpha}|p|^{-\alpha}$ on $L^p(\mathbb R^N)$ is calculated explicitly. <https://doi.org/10.1007/bf01609852>
- Rupert L. Frank, Elliott H. Lieb and Robert Seiringer, *Hardy–Lieb–Thirring inequalities for fractional Schrödinger operators*, Journal of the American Mathematical Society 21 (2008), no. 4, 925–950, §2.1, Eqs. (2.1) and (2.2), and §4, Proposition 4.1 and Remark 4.2; numbers from arXiv:math/0610593v2. <https://doi.org/10.1090/s0894-0347-07-00582-6>
- Tosio Kato, *Perturbation Theory for Linear Operators*, Classics in Mathematics, Springer, 1995, Chapter V (Operators in Hilbert spaces, pp. 251–308). <https://doi.org/10.1007/978-3-642-66282-9>
