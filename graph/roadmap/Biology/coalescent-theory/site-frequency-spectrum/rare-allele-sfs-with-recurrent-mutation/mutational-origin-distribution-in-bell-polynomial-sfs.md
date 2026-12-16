# Distribution and expectation of mutational origins in the Bell-polynomial rare-allele SFS

Let $(\xi_i)_{i \ge 1}$ be a sequence of strictly positive real numbers with $\xi_0 = \sum_{i=1}^{\infty} \xi_i / i! < \infty$, and let the rare-allele sample count $K \in \mathbb{N}_0$ follow the Bell-polynomial sampling law

$$p_k = e^{-\xi_0}\,\frac{B_k(\xi_1, \dots, \xi_k)}{k!}, \qquad k \in \mathbb{N}_0,$$

arising from the Feller branching diffusion with recurrent mutation (where $\xi_i / i! = \int_0^t f\,q_i(t; s)\,ds$ is the expected number of independent mutational lineages present in $i$ sampled copies). Let $M$ be the number of distinct mutational origins contributing at least one sampled copy to the observed allele, so $M = 0$ when $K = 0$ and $M \in \{1, \dots, k\}$ when $K = k \ge 1$. Write $B_{k,m}(\xi_1, \dots, \xi_{k-m+1})$ for the $(k, m)$-th partial Bell polynomial, which satisfies $B_k(\xi_1, \dots, \xi_k) = \sum_{m=1}^{k} B_{k,m}(\xi_1, \dots, \xi_{k-m+1})$ for $k \ge 1$.

**Theorem.** For every integer $k \ge 1$:

1. *(Joint and conditional distribution of mutational origins.)* For every $m \in \{1, \dots, k\}$, the joint probability of observing $k$ sampled copies arising from $m$ distinct mutational origins is

$$\mathbb{P}(K = k,\, M = m) = e^{-\xi_0}\,\frac{B_{k,m}(\xi_1, \dots, \xi_{k-m+1})}{k!},$$

and the conditional distribution of the number of mutational origins given $K = k$ is

$$\mathbb{P}(M = m \mid K = k) = \frac{B_{k,m}(\xi_1, \dots, \xi_{k-m+1})}{B_k(\xi_1, \dots, \xi_k)}.$$

In particular, since $B_{k,1}(\xi_1, \dots, \xi_k) = \xi_k$, the conditional probabilities of a single origin and of multiple (recurrent) origins are

$$\mathbb{P}(M = 1 \mid K = k) = \frac{\xi_k}{B_k(\xi_1, \dots, \xi_k)}, \qquad \mathbb{P}(M > 1 \mid K = k) = 1 - \frac{\xi_k}{B_k(\xi_1, \dots, \xi_k)}.$$

2. *(Expected number of mutational origins.)* The conditional expectation of $M$ given $K = k$ satisfies

$$\mathbb{E}[M \mid K = k] = \sum_{i=1}^{k} \binom{k}{i}\,\frac{B_{k-i}(\xi_1, \dots, \xi_{k-i})\,\xi_i}{B_k(\xi_1, \dots, \xi_k)},$$

where the $i$-th summand equals the conditional expected number of mutational origins contributing exactly $i$ copies among the $k$ sampled copies.

## Depends on

- [Rare-allele site frequency spectrum of the Feller branching diffusion with recurrent mutation](rare-allele-sfs-of-feller-branching-diffusion.md)
- [Partial Bell polynomial](../../../../Combinatorics/stirling-bell-eulerian/bell-fubini-numbers/partial-bell-polynomial.md)
- [Complete Bell polynomials](../../../../Analysis/special-functions/elementary-transcendental-functions/exponential-autonomous-functions/complete-bell-polynomial.md)

## Expansion

1. Form the bivariate exponential generating function of the partial Bell polynomials, $\sum_{k=0}^\infty \sum_{m=0}^k B_{k,m}(\xi)\,u^m t^k / k! = \exp\bigl(u \sum_{i=1}^\infty \xi_i t^i / i!\bigr)$, and identify its normalized coefficients with the compound-Poisson law of $(K, M)$ when the numbers of origins of size $i$ are independent $\mathrm{Poisson}(\xi_i/i!)$ random variables.
2. Check that $\xi_i > 0$ implies $B_k(\xi_1, \dots, \xi_k) > 0$, normalize by $p_k$ to obtain $\mathbb{P}(M = m \mid K = k)$, and specialize $m = 1$ using $B_{k,1}(\xi_1, \dots, \xi_k) = \xi_k$ to obtain SI Eq. (12).
3. Differentiate the bivariate generating function with respect to $u$ at $u = 1$, expand the Cauchy product of $\sum_{i=1}^\infty \xi_i t^i/i!$ with $\sum_{j=0}^\infty B_j(\xi) t^j/j!$, and extract the coefficient of $t^k/k!$ to prove SI Eq. (13).

## Sources

- J. G. Schraiber, J. P. Spence, and M. D. Edge, "Estimation of demography and mutation rates from one million haploid genomes", *The American Journal of Human Genetics* 112(9) (2025), 2152–2166, <https://doi.org/10.1016/j.ajhg.2025.07.008> (PMC12461025), Supplemental Information §§3.2, 7.1–7.2, Eqs. (12)–(13).
