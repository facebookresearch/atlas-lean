# The sharp sampling bound near Nyquist after erasing consecutive samples

Fix an integer $n\ge0$ and $0<\delta<\pi$. A complex signal has angular spectrum supported on $I_\delta=[-\pi+\delta,\pi-\delta]$: for $G\in L^2(I_\delta)$ write $f(t)=(2\pi)^{-1}\int_{I_\delta}G(\theta)e^{it\theta}\,d\theta$. Sample at every integer except a block $J$ of $n+1$ consecutive integers. The least fraction of squared sample energy that survives is

$$
 A_n(\delta)=\inf_{G\ne0}\frac{\sum_{k\notin J}|f(k)|^2}{\sum_{k\in\mathbb Z}|f(k)|^2}=\lambda_{\min}\left[\frac{1}{2\pi}\int_{-\delta}^{\delta}e^{i(j-k)\theta}\,d\theta\right]_{j,k=0}^{n}.
$$

The infimum is attained and is strictly positive. The matrix has diagonal $\delta/\pi$ and off-diagonal $\sin((j-k)\delta)/(\pi(j-k))$. As the band approaches the critical one, with the number of erasures fixed,

$$
 A_n(\delta)\sim \frac{4^n}{\pi(2n+1)\binom{2n}{n}^3}\,\delta^{2n+1}\qquad(\delta\downarrow0).
$$

The power and constant refer to the squared-energy fraction, not the ratio of norms. At the critical band $\delta=0$ some nonzero signals have all their surviving samples equal to zero.

## Depends on

- [Band Limited Signal](band-limited-signal.md): use angular frequency $\theta=2\pi\xi$; integration against $d\theta/(2\pi)$ gives the continuous representative since a square-integrable spectrum on this finite interval is integrable.
- [Sample Signal](sample-signal.md): erasing a block means discarding those entries of the bilateral integer sample sequence. Translating $J$ multiplies the spectrum by a unit-modulus exponential and changes neither extremal ratio.

## Proof depends on

- [Sampling theorem for square-integrable band-limited functions](sampling-theorem-for-square-integrable-band-limited-functions.md): extend $G$ by zero on the rest of the frequency circle. With normalized circle measure, $f(k)$ is its Fourier coefficient at $-k$, so this is ordinary full-lattice sampling in circle coordinates.
- [Parseval's identity on the circle](../../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): Parseval gives the denominator $\|G\|_2^2$. We may use exponents $0,\ldots,n$ for the erased coefficients after modulation. If $R$ extracts these coefficients from the band subspace, the largest possible lost fraction is $\|R\|^2$. Its adjoint sends a coefficient vector to the restriction of its trigonometric polynomial to $I_\delta$. Thus $RR^*$ is the band Gram matrix. Its complement in the identity matrix is the Gram matrix on the missing *frequency* arc by orthogonality on the full circle. Rotating that arc through angle $\pi$ to $[-\delta,\delta]$ conjugates the matrix by the diagonal signs $(-1)^j$ and does not change its eigenvalues.
- [The spectral norm is the largest singular value](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md): the lost fraction is the top eigenvalue of $RR^*$ (equivalently maximize $\|R^*v\|^2$ on the finite-dimensional unit sphere). It is positive since the band has positive length. For a corresponding unit eigenvector $v$, the nonzero spectrum $R^*v$ attains that lost fraction. Subtracting from one gives the displayed minimum. The quadratic form of the rotated complementary matrix is $\int_{-\delta}^{\delta}|p(e^{i\theta})|^2 d\theta/(2\pi)$ for a degree-at-most-$n$ polynomial $p$ of squared coefficient norm one. It is positive: a polynomial zero almost everywhere on a nonempty arc has infinitely many roots and vanishes identically. Compactness of the coefficient sphere then gives a positive minimum. At $\delta=0$ an erased Fourier character itself is an admissible spectrum with no surviving coefficient.
- [Shifted Legendre polynomials](../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md): write $B=\binom{2n}{n}$, $w_\delta(u)=(e^{i\delta u}-1)/(i\delta)$ on $[-1,1]$. Write $p(z)=\sum_{j=0}^n a_j(z-1)^j$ and put $b_j=a_j(i\delta)^{j-n}$. Exactly,

$$
 \delta^{-(2n+1)}\int_{-\delta}^{\delta}|p(e^{i\theta})|^2\frac{d\theta}{2\pi}
 =\frac1{2\pi}\int_{-1}^1\left|\sum_{j=0}^n b_j w_\delta(u)^j\right|^2du.
$$

Here $w_\delta\to u$ uniformly by the exponential Taylor bound. For any fixed monic degree-$n$ polynomial $q$, take $p_\delta(z)=(i\delta)^n q((z-1)/(i\delta))$. Its ordinary coefficient vector tends to that of $(z-1)^n$, whose squared norm is $\sum_j\binom nj^2=B$ by extracting degree $n$ in $(1+x)^{2n}$. After normalization the resulting limit on the right is $\int_{-1}^1|q|^2/(2\pi B)$. In particular the scaled minima are bounded. The monic polynomial with least integral is the rescaled shifted Legendre polynomial: from its coefficient formula $P_n$ has leading coefficient $(-1)^n B$, so $q_*(u)=(-1)^n2^n P_n((u+1)/2)/B$ is monic.
- [Orthogonality and $L^2$-norm of shifted Legendre polynomials](../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-orthogonality.md): orthogonality to every lower-degree polynomial (also with complex coefficients by linearity) gives $\int|q|^2=\int|q_*|^2+\int|q-q_*|^2$ for any monic $q$ of degree $n$, on $[-1,1]$. Its squared norm after the affine substitution is $2\cdot4^n/((2n+1)B^2)$. Using $q_*$ in the preceding construction proves the claimed upper asymptotic.

For the converse take coefficient-normalized minimizers along a sequence $\delta\downarrow0$ realizing the lower limit. The Gram matrices of $1,w_\delta,\ldots,w_\delta^n$ on $[-1,1]$ converge entrywise, hence in norm, to the Gram matrix of $1,u,\ldots,u^n$. The latter is positive definite since a nonzero polynomial cannot vanish on the whole interval. Its smallest eigenvalue is positive, so for all sufficiently small $\delta$ the integral on the right of the rescaled identity is at least a fixed positive multiple of $\sum|b_j|^2$. Bounded scaled minima therefore give a bounded coefficient sequence. Extract a subsequence with all $b_j\to\beta_j$. Then $a_j=(i\delta)^{n-j}b_j\to0$ for $j<n$ and $a_n\to\beta_n$. Coefficient normalization in the ordinary power basis forces $B|\beta_n|^2=1$. The scaled minima on this subsequence converge to $(2\pi)^{-1}\int_{-1}^1|\sum\beta_j u^j|^2du$ by uniform convergence. Dividing this limit polynomial by $\beta_n$ makes it monic, so the lower limit is at least $\int|q_*|^2/(2\pi B)$. Substitution gives the announced constant, including $n=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier coefficients, orthogonality and Parseval normalization on an interval. The missing-block sampling bound and its sharp fixed-block asymptotic at critical bandwidth are deductions here.
