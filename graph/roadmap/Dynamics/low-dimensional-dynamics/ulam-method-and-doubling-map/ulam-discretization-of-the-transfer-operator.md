# Ulam's discretization of the transfer operator

Ulam's method approximates the invariant density of an interval map by a finite Markov chain. Its matrix records, for $n$ equal subintervals of $[0,1]$, the fraction of each subinterval that the map sends into each other one; stationary vectors of the matrix define step densities, the method's approximations.

Let $m$ be Lebesgue measure on $[0,1]$ and $T : [0,1] \to [0,1]$ measurable. For $n \ge 1$ let $I_i = [(i-1)/n, i/n)$ for $1 \le i < n$ and $I_n = [(n-1)/n, 1]$. Ulam's matrix is

$$
P^{(n)}_{ij} = \frac{m(I_i \cap T^{-1} I_j)}{m(I_i)} = n \, m(I_i \cap T^{-1} I_j), \qquad 1 \le i, j \le n .
$$

1. $P^{(n)}$ is row-stochastic: $P^{(n)}_{ij} \ge 0$ and $\sum_j P^{(n)}_{ij} = 1$, because the sets $T^{-1} I_j$ partition $[0,1]$.
2. $P^{(n)}$ has a stationary probability row vector $p$, $p P^{(n)} = p$.
3. Suppose $T$ is nonsingular ($m(A) = 0$ implies $m(T^{-1}A) = 0$) and let $\mathcal L$ be its transfer (Perron–Frobenius) operator on $L^1(m)$, defined by $\int_A \mathcal L f \, dm = \int_{T^{-1} A} f \, dm$ for measurable $A$. Let $\pi_n$ be the conditional expectation onto the step functions of the partition (average over each $I_i$). For a step function $f$ with masses $v_i = \int_{I_i} f \, dm$, the step function $\pi_n \mathcal L f$ has masses $(v P^{(n)})_j$ on $I_j$. In particular $f_n = n \sum_j p_j \mathbf 1_{I_j}$ is a probability density with $\pi_n \mathcal L f_n = f_n$.

Example: for the doubling map $T x = 2x \bmod 1$ and even $n$, each row of $P^{(n)}$ has two entries $1/2$, the matrix is doubly stochastic, the uniform vector is stationary, and $f_n = 1$ is the exact invariant density. In general $f_n$ only approximates an invariant density, and a stationary vector need not be unique.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1: the sets $I_i \cap T^{-1} I_j$, $1 \le j \le n$, partition $I_i$. Part 2: the averages $\frac1N \sum_{k<N} q (P^{(n)})^k$ of any probability vector $q$ lie in the compact simplex, and any limit point is stationary. Part 3: by the defining identity, $\int_{I_j} \mathcal L \mathbf 1_{I_i} \, dm = m(I_i \cap T^{-1} I_j)$, and linearity in $f = \sum_i v_i \mathbf 1_{I_i} / m(I_i)$ gives the masses; $f_n \ge 0$ and $\int f_n \, dm = \sum_j p_j = 1$. For the doubling map, $T$ maps $I_i$ affinely onto two consecutive intervals of the partition, each receiving half of $m(I_i)$.

## Sources

- S. M. Ulam, *A Collection of Mathematical Problems*, Interscience Tracts in Pure and Applied Mathematics 8, Interscience, New York, 1960 (no DOI; the problem of approximating invariant measures by finite Markov chains).
- T.-Y. Li, "Finite approximation for the Frobenius-Perron operator. A solution to Ulam's conjecture", *Journal of Approximation Theory* 17 (1976), 177–186. [doi:10.1016/0021-9045(76)90037-X](https://doi.org/10.1016/0021-9045(76)90037-X)
