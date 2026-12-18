# Circular-law instability threshold of the silent state at unit coupling gain

By the circular law for i.i.d. Gaussian random matrices, the silent equilibrium of the Sompolinsky–Crisanti–Sommers rate network is asymptotically linearly stable for $g < 1$ and loses stability precisely at the critical coupling gain $g_c = 1$.

**Theorem.** In the $N$-unit Sompolinsky–Crisanti–Sommers network with $J_{ij} \stackrel{\mathrm{i.i.d.}}{\sim} \mathcal{N}(0, g^2/N)$ ($g > 0$) and $\phi(0) = 0, \phi'(0) = 1$, the Jacobian matrix at the silent equilibrium $x = 0$ is $A_N = -I_N + J$.

1. As $N \to \infty$, the empirical spectral distribution of $J$ converges almost surely (and in probability) to the uniform law on the closed complex disk $\{z \in \mathbb{C} : |z| \le g\}$, and the spectral radius $\rho(J)$ and maximal real part $\max_k \operatorname{Re}(\lambda_k(J))$ both converge almost surely to $g$.
2. Consequently, the spectral abscissa of the Jacobian satisfies

    $$
    \lim_{N \to \infty} \max_{1 \le k \le N} \operatorname{Re}\bigl(\lambda_k(-I_N + J)\bigr) = g - 1
    $$

    almost surely: with probability tending to $1$, $x = 0$ is locally exponentially stable for $0 < g < 1$ and linearly unstable for $g > 1$.

**Derivation.** Since $\phi'(0) = 1$, linearizing $\dot{x} = -x + J\phi(x)$ at $x = 0$ gives $\dot{\delta x} = (-I_N + J)\delta x$. Shifting the spectrum of $J$ by $-1$ translates the Ginibre circular disk of radius $g$ to the disk centered at $-1$ of radius $g$, whose rightmost point crosses the imaginary axis at $g_c = 1$. The almost-sure convergence of the spectral edge $\rho(J) \to g$ (Geman 1986; Tao–Vu 2010) excludes outlier eigenvalues outside the disk.

## Depends on

- [Sompolinsky–Crisanti–Sommers random recurrent rate network](sompolinsky-crisanti-sommers-random-rate-network.md)

## Proof depends on

- [Sompolinsky–Crisanti–Sommers random recurrent rate network](sompolinsky-crisanti-sommers-random-rate-network.md)

## Expansion

1. Formalize the Ginibre circular law for i.i.d. centered Gaussian matrices $J_{ij} \sim \mathcal{N}(0, g^2/N)$ (Tao–Vu 2010) and Geman's (1986) almost-sure spectral-radius convergence $\rho(J) \to g$.
2. Deduce $\max_k \operatorname{Re}(\lambda_k(-I_N + J)) \to g - 1$ almost surely and apply Hartman–Grobman / linear-stability criteria to establish local exponential stability ($g < 1$) and instability ($g > 1$).

## Sources

- H. Sompolinsky, A. Crisanti, and H. J. Sommers, "Chaos in random neural networks," *Physical Review Letters* 61(3) (1988), 259–262. <https://doi.org/10.1103/PhysRevLett.61.259>
- S. Geman, "The spectral radius of large random matrices," *Annals of Probability* 14(4) (1986), 1318–1328. <https://doi.org/10.1214/aop/1176992372>
- T. Tao and V. Vu, "Random matrices: universality of ESDs and the circular law," *Annals of Probability* 38(5) (2010), 2023–2065. <https://doi.org/10.1214/10-AOP534>
