# Circular-law instability threshold of the silent state at unit coupling gain

By the circular law for i.i.d. Gaussian random matrices and a separate bound on the spectral radius, the limiting spectral abscissa at the silent equilibrium of the Sompolinsky–Crisanti–Sommers rate network crosses zero at the coupling gain $g = 1$. This limit alone gives no sign at $g = 1$ itself.

**Theorem.** In the $N$-unit Sompolinsky–Crisanti–Sommers network with $J_{ij} \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, g^2/N)$ ($g > 0$) and $\phi(0) = 0, \phi'(0) = 1$, the Jacobian matrix at the silent equilibrium $x = 0$ is $A_N = -I_N + J$.

1. As $N \to \infty$, the empirical spectral distribution of $J$ converges almost surely (and in probability) to the uniform law on the closed complex disk $\{z \in \mathbb{C} : |z| \le g\}$, and the spectral radius $\rho(J)$ and maximal real part $\max_k \operatorname{Re}(\lambda_k(J))$ both converge almost surely to $g$.
2. Consequently, the spectral abscissa of the Jacobian satisfies

    $$
    \lim_{N \to \infty} \max_{1 \le k \le N} \operatorname{Re}\bigl(\lambda_k(-I_N + J)\bigr) = g - 1
    $$

    almost surely: with probability tending to $1$, $x = 0$ is locally exponentially stable for $0 < g < 1$ and linearly unstable for $g > 1$.

**Derivation.** Since $\phi'(0) = 1$, linearizing $\dot{x} = -x + J\phi(x)$ at $x = 0$ gives $\dot{\delta x} = (-I_N + J)\delta x$. Shifting the spectrum of $J$ by $-1$ translates the Ginibre circular disk of radius $g$ to the disk centered at $-1$ of radius $g$, whose rightmost point crosses the imaginary axis at $g_c = 1$. The almost-sure convergence of the spectral edge $\rho(J) \to g$ (Geman 1986; Tao–Vu 2010) gives, for every $\varepsilon > 0$, that almost surely for all large $N$ no eigenvalue of $J$ has modulus above $g + \varepsilon$.

## Depends on


- [Sompolinsky–Crisanti–Sommers random recurrent rate network](sompolinsky-crisanti-sommers-random-rate-network.md)
- [Empirical spectral distribution of a complex matrix](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/complex-matrix-empirical-spectral-distribution.md)

## Proof depends on


- [Sompolinsky–Crisanti–Sommers random recurrent rate network](sompolinsky-crisanti-sommers-random-rate-network.md)
- [Circular law for non-Hermitian i.i.d. random matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/circular-law/circular-law-for-iid-matrices.md)

## Expansion

1. For the Gaussian bulk limit, take the matrices $\sqrt{N}J_N/g$ for all $N$ as the upper left $N\times N$ blocks of one infinite array of independent standard real Gaussians, apply the circular law to them, and dilate the limiting measure by $g$. Establish separately Geman’s almost-sure spectral-radius limit $\rho(J_N)\to g$; convergence of the empirical spectral distributions alone does not exclude outlying eigenvalues.
2. Deduce that the largest eigenvalue real part of $J_N$ tends almost surely to $g$: the bulk limit supplies the lower bound through positive mass near the right edge of the disk, and the spectral-radius limit supplies the upper bound. Use the eigenvalue shift by $-1$ to obtain the almost-sure spectral-abscissa limit $g-1$ for $-I_N+J_N$. Apply the linearization criteria to show that the silent equilibrium is locally exponentially stable with probability tending to one for $0<g<1$ and unstable with probability tending to one for $g>1$.

## Sources

- H. Sompolinsky, A. Crisanti, and H. J. Sommers, "Chaos in random neural networks," *Physical Review Letters* 61(3) (1988), 259–262. <https://doi.org/10.1103/PhysRevLett.61.259>
- S. Geman, "The spectral radius of large random matrices," *Annals of Probability* 14(4) (1986), 1318–1328. <https://doi.org/10.1214/aop/1176992372>
- T. Tao and V. Vu, "Random matrices: universality of ESDs and the circular law," *Annals of Probability* 38(5) (2010), 2023–2065. <https://doi.org/10.1214/10-AOP534>
