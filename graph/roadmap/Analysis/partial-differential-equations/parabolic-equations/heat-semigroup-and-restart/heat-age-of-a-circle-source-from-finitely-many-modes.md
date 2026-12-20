# Heat age of a circle source from finitely many modes

On the circle $\mathbb R/(2\pi\mathbb Z)$, start heat flow from a nonzero positive measure consisting of **at most $n$ point masses**, $n\ge1$. All the mass evolves for the same unknown time $t\ge0$ with known diffusivity $\kappa>0$; there is no background term. From one snapshot measure the mass and just its first $n$ complex Fourier coefficients, including their phases. Divide by the measured mass and write $b_0=1$, $b_{-k}=\bar b_k$. In heat-age units $\tau=\kappa t$ the model reads

$$ b_k=e^{-\tau k^2}\int e^{-ikx}\,d\mu(x),\qquad 1\le k\le n,$$

where $\mu$ is the initial **probability** measure. Both $\tau$ and $\mu$ are determined. With only the first $n-1$ modes even the age need not be determined. Multiplying the recovered weights by the measured mass restores the physical source. Zero mass, if allowed, forces the zero measure and zero coefficients, but gives no age.

**Range and reconstruction.** For $s\ge0$ form the $(n+1)$-square Hermitian matrix

$$ M(s)_{ij}=e^{s(j-i)^2}b_{j-i},\qquad 0\le i,j\le n.$$

For positive mass reject if $M(0)$ is not positive semidefinite or if $b_1=\cdots=b_n=0$. These are the only rejections. Otherwise the age is the **last** $s$ at which $M(s)\succeq0$. It lies between zero and $\min_{k:\,b_k\ne0,\ 1\le k\le n} k^{-2}\log(1/|b_k|)$. At that last $s$ the matrix is singular; earlier feasible matrices are positive definite. Take any nonzero kernel vector $v$ of $M(s)$ and all unit-circle zeros of $P(z)=\sum_{j=0}^n v_jz^j$. Recover weights at those roots by the Vandermonde equations for moments $e^{sk^2}b_k$ (including mass one), discarding zero weights. A root $z$ represents the location $x$ with $e^{-ix}=z$. The number of remaining distinct locations is exactly $\operatorname{rank}M(s)$.

**Uniform age stability.** For two such normalized records with ages in $[0,S]$, $0<S<\infty$, put $\epsilon=\max_{1\le k\le n}|b_k-\widetilde b_k|$. Then

$$ |\tau-\widetilde\tau|\le C(n,S)\,\epsilon^{1/n}.$$

This estimate does not require a minimum weight, a minimum separation of locations, or knowledge of their actual count. It concerns the age, not uniform recovery of individually labeled atoms. The exponent $1/n$ is best possible for every $n$, even with the mass fixed at one.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../harmonic-analysis/fourier-series/fourier-coefficients/convolutions-and-translates-on-the-circle/t.md): the space on which the source and its heat evolution live.
- [Fourier coefficients of a measure on the circle](../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-coefficients-of-measures-on-the-circle/fourier-coeff-measure.md): here with the negative-exponential convention $\int e^{-ikx}\,d\mu(x)$; heat flow for time $t$ multiplies the $k$-th coefficient by $e^{-\kappa tk^2}$.

## Proof depends on

- [Feature map of a positive-definite kernel](../../../hilbert-spaces/positive-definite-kernels/exists-feature-map-of-is-pos-def-kernel.md): Gram factorization of a positive semidefinite matrix.
- [Gaussian quadrature is exact to degree 2n + 1](../../../numerical-analysis/quadrature-interpolation-and-differentiation/numerical-quadrature/gaussian-quadrature-is-exact-to-degree-2n-plus-1.md): positive quadrature rules exact up to degree $2n-1$.

## Expansion

A good expansion links:

- a page defining heat evolution of a measure on the circle;
- a page stating the finite trigonometric moment problem: a Hermitian Toeplitz matrix $[c_{j-i}]_{i,j=0}^n$ with $c_0=1$ is positive semidefinite exactly when $c_0,\ldots,c_n$ are the moments of a probability measure on the unit circle, which can be taken with at most rank-many atoms;
- a page stating that a singular positive semidefinite Toeplitz matrix of this kind has a unique representing measure, with as many atoms as its rank;
- a page stating that the Gaussian matrix $[e^{-h(i-j)^2}]_{i,j=0}^n$ is positive definite for $h>0$, with a lower bound of order $h^n$;
- a page stating that the Schur (entrywise) product of positive semidefinite matrices is positive semidefinite;
- a page on Gaussian quadrature for the standard normal law on the real line.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5, (4.5.18)–(4.5.22), printed p. 162, for the complex Fourier series, coefficients and orthogonality; §6.1.1, (6.1.5), printed p. 209, for decay of a separated heat mode, and §6.1.3(c), printed p. 212, for periodic boundary conditions. The main result is derived here.
