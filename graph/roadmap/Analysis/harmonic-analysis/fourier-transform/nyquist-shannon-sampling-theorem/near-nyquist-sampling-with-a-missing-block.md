# The sharp sampling bound near Nyquist after erasing consecutive samples

Fix an integer $n\ge0$ and $0<\delta<\pi$. A complex signal has angular spectrum supported on $I_\delta=[-\pi+\delta,\pi-\delta]$: for $G\in L^2(I_\delta)$ write $f(t)=(2\pi)^{-1}\int_{I_\delta}G(\theta)e^{it\theta}\,d\theta$. Sample at every integer except a block $J$ of $n+1$ consecutive integers. The least fraction of squared sample energy that survives is

$$
 A_n(\delta)=\inf_{G\ne0}\frac{\sum_{k\notin J}|f(k)|^2}{\sum_{k\in\mathbb Z}|f(k)|^2}=\lambda_{\min}\left[\frac{1}{2\pi}\int_{-\delta}^{\delta}e^{i(j-k)\theta}\,d\theta\right]_{j,k=0}^{n}.
$$

The infimum is attained and is strictly positive. The matrix has diagonal $\delta/\pi$ and off-diagonal $\sin((j-k)\delta)/(\pi(j-k))$. It is the discrete prolate spheroidal spectral-concentration matrix $T(n+1,\delta/(2\pi))$, so $A_n(\delta)=\lambda_n(n+1,\delta/(2\pi))$, its smallest eigenvalue. As $\delta\downarrow0$, so that the band approaches the critical band $[-\pi,\pi]$, with the number of erasures fixed,

$$
 A_n(\delta)\sim \frac{4^n}{\pi(2n+1)\binom{2n}{n}^3}\,\delta^{2n+1}\qquad(\delta\downarrow0).
$$

The power and constant refer to the squared-energy fraction, not the ratio of norms. At the critical band $\delta=0$ some nonzero signals have all their surviving samples equal to zero.

## Depends on

- [Band Limited Signal](band-limited-signal.md)
- [Sample Signal](sample-signal.md)
- [Slepian discrete prolate spheroidal sequences (DPSS)](../../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/discrete-prolate-spheroidal-sequences.md)

## Proof depends on

- [Erased-block sample energy and the complementary-arc concentration matrix](erased-block-energy-and-the-complementary-arc-concentration-matrix.md): the erased-block energy fraction as an extreme eigenvalue, and $I-M=DT_\delta D$ for the complementary arc.
- [Variational spectral-concentration optimality and tridiagonal commutation of DPSS](../../../../InformationTheory/signal-processing/neural-time-frequency-and-spectral-analysis/slepian-spectral-concentration-optimality.md): every eigenvalue of $T(N,W)$ lies in $(0,1)$, for $0<W<1/2$.
- [Smallest eigenvalue of a narrow-arc concentration matrix](smallest-eigenvalue-of-a-narrow-arc-concentration-matrix.md): the order $\delta^{2n+1}$ and constant of the smallest eigenvalue of $T_\delta$, in terms of $m_n$.
- [Least squared $L^2(-1,1)$ norm of a monic polynomial](../../../../Algebra/orthogonal-polynomials/shifted-legendre-polynomials/least-squared-l2-norm-of-a-monic-polynomial.md): the least value $m_n=2\cdot4^n/\bigl((2n+1)\binom{2n}{n}^2\bigr)$ of $\int_{-1}^1|p|^2$ over monic $p$ of degree $n$.
- [Orthonormality of the circle characters](../../fourier-series/fourier-basis-of-the-circle/orthonormal.md): the characters $e^{ik\theta}$ are orthonormal on the circle, for the example at $\delta=0$.

## Expansion

- Check the complex Fourier coefficients, orthogonality and Parseval normalization on an interval against Victor Ivrii, *Partial Differential Equations*, §4.5.5, (4.5.18)–(4.5.22), p. 162.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier coefficients, orthogonality and Parseval normalization on an interval. The main result is derived here.
