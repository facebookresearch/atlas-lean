# Adleman–Pomerance–Rumely deterministic primality testing

Adleman, Pomerance and Rumely give a deterministic primality test running in $(\log n)^{c \log \log \log n}$ time, the first deterministic test of nearly polynomial complexity, based on Gauss and Jacobi sums in cyclotomic rings and the existence of auxiliary integers with many prime factors.

**Theorem (Adleman, Pomerance and Rumely, 1983).** There are an effectively computable absolute constant $c > 0$ and a deterministic algorithm that, given an integer $n \ge 16$ (so that $\log \log \log n > 0$), correctly decides whether $n$ is prime, using at most

$$
(\log n)^{c \log \log \log n}
$$

bit operations.

## Expansion

Choose a squarefree integer $t$ with $t = (\log n)^{O(\log \log \log n)}$ such that the product $s$ of the primes $q$ with $q - 1 \mid t$ satisfies $s > \sqrt n$; the existence of such $t$ is an analytic number-theoretic estimate proved in the paper. For each prime $p \mid t$ and each prime $q \mid s$ with $p \mid q - 1$, the algorithm computes Gauss sums $\tau(\chi)$ of characters $\chi$ of order $p^k$ modulo $q$ in the ring $\mathbb{Z}[\zeta_{p^k}, \zeta_q]/(n)$ and tests congruences such as $\tau(\chi)^n \equiv \chi(n)^{-n}\, \tau(\chi^n)$, which hold when $n$ is prime because raising to the $n$-th power is a ring endomorphism modulo a prime $n$ (equivalently, conditions on Jacobi sums, which live in the smaller ring $\mathbb{Z}[\zeta_{p^k}]$). If $n$ passes these tests (and a few auxiliary conditions), every prime divisor $r$ of $n$ satisfies $r \equiv n^i \pmod s$ for some $0 \le i < t$, so checking the $t$ residues $n^i \bmod s$ for nontrivial divisors of $n$ decides primality.

The running time is dominated by $t^{O(1)}$ operations in rings of rank at most $t$ over $\mathbb{Z}/n\mathbb{Z}$, which is $(\log n)^{O(\log \log \log n)}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Gauss sums and Jacobi sums of Dirichlet characters of prime-power order, and their relations in cyclotomic rings.
- The higher power-residue congruences satisfied by Gauss sums when $n$ is prime, and the conclusion they force on the prime divisors of $n$.
- The estimate that some $t \le (\log n)^{c \log \log \log n}$ has $\prod_{q \text{ prime},\ q - 1 \mid t} q > \sqrt n$.
- Arithmetic in $\mathbb{Z}[\zeta_m]/(n)$ with polynomially many bit operations per ring operation in $\log n$ and $m$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. M. Adleman, C. Pomerance and R. S. Rumely, "On Distinguishing Prime Numbers from Composite Numbers", Annals of Mathematics 117(1) (1983), 173–206, [https://doi.org/10.2307/2006975](https://doi.org/10.2307/2006975) (main result, as stated in the introduction: a deterministic primality test running in time $(\log n)^{c \log \log \log n}$).
