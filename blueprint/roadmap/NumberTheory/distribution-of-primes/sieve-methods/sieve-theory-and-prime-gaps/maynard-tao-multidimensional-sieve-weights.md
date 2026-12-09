# Maynard–Tao multidimensional Selberg sieve weights

For an admissible $k$-tuple $\mathcal{H} = \{h_1, \dots, h_k\}$, truncation level $R \ge 2$, and smooth compactly supported profile $F$ on Maynard's simplex $\mathcal{R}_k$, the Maynard–Tao weights assign independent divisor variables $d_1, \dots, d_k$ to the linear forms $n + h_1, \dots, n + h_k$.

Let $\mathcal{H} = \{h_1, \dots, h_k\} \subset \mathbb{Z}_{\ge 0}$ be an admissible $k$-tuple of $k \ge 2$ distinct integers, let $W := \prod_{p \le D_0} p$ be the $W$-trick primorial modulus (with $D_0 = \log\log\log N$ and $v_0 \pmod W$ chosen so $\gcd(v_0 + h_i, W) = 1$ for every $1 \le i \le k$), let $R \ge 2$ be a truncation level, and let $F \colon [0, \infty)^k \to \mathbb{R}$ be a smooth function supported on [Maynard's simplex](../gpy-maynard-sieve/maynard-simplex.md) $\mathcal{R}_k = \{t \in [0, \infty)^k : \sum_{i=1}^k t_i \le 1\}$.

For $k$-tuples of positive integers $(d_1, \dots, d_k)$ with $d := \prod_{i=1}^k d_i$ squarefree and $\gcd(d, W) = 1$, define the Maynard–Tao multidimensional Selberg sieve weights by

$$
\lambda_{d_1, \dots, d_k} := \left(\prod_{i=1}^{k} \mu(d_i)\right) \left(\prod_{i=1}^{k} d_i\right)
\sum_{\substack{r_1, \dots, r_k \ge 1 \\ d_i \mid r_i \; \forall i \\ \gcd(\prod r_i, W) = 1}}
\frac{\mu\!\left(\prod_{i=1}^k r_i\right)^2}{\prod_{i=1}^k \varphi(r_i)}\,
F\!\left(\frac{\log r_1}{\log R}, \dots, \frac{\log r_k}{\log R}\right)
$$

(supported on $\prod_{i=1}^k d_i < R$), and the corresponding nonnegative sieve weight at $n \equiv v_0 \pmod W$ by

$$
w_n := \left(\sum_{\substack{d_1, \dots, d_k \\ d_i \mid (n + h_i) \; \forall i}} \lambda_{d_1, \dots, d_k}\right)^2 \ge 0.
$$

Allowing $F$ to depend separately on all $k$ normalized divisor scales $\frac{\log d_i}{\log R}$ rather than only on their sum breaks the GPY barrier $\theta = \tfrac{1}{2}$ and makes the variational ratio $M_k$ grow like $\log k$.

## Depends on

- [Maynard's simplex](../gpy-maynard-sieve/maynard-simplex.md)
- [Admissible profiles for $M_k$](../gpy-maynard-sieve/is-maynard-profile.md)
- [Admissible finite sets of integers](../../prime-patterns/hardy-littlewood-prime-tuples-conjecture/is-admissible-finset.md)
- [Möbius function](../../../arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)
- [Euler's totient function](../../../arithmetic-functions/divisor-totient-functions/euler-totient.md)

## Proof depends on

None.

## Sources

- J. Maynard, *Small gaps between primes*, [Ann. of Math. (2) 181 (2015), no. 1, 383–413](https://doi.org/10.4007/annals.2015.181.1.7), Section 4, equation (4.2), and Section 5, equation (5.2).
