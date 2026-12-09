# Goldston–Pintz–Yıldırım unconditional theorem on small gaps between primes

Consecutive primes exhibit arbitrarily small gaps relative to the average spacing $\log p_n$: unconditionally, $\liminf_{n \to \infty} (p_{n+1} - p_n)/\log p_n = 0$.

Let $p_1 = 2 < p_2 = 3 < p_3 = 5 < \cdots$ be the sequence of prime numbers in increasing order. Then unconditionally,

$$
\liminf_{n \to \infty} \frac{p_{n+1} - p_n}{\log p_n} = 0.
$$

That is, for every $\eta > 0$ there exist infinitely many indices $n \ge 1$ such that $p_{n+1} - p_n < \eta \log p_n$. This was the breakthrough unconditional theorem of Goldston, Pintz, and Yıldırım (2009, Theorem 2), obtained from every level of distribution $\theta < \tfrac{1}{2}$ supplied by the Bombieri–Vinogradov theorem together with one-dimensional GPY sieve weights averaged over admissible $k$-tuples of diameter $H \asymp \eta \log N$ (later strengthened to bounded prime gaps by [Zhang's 2014 bound](../../prime-gaps-short-intervals/bounded-gaps-between-primes/zhang2014-upper-bound.md) and the [Maynard–Tao theorem](../../prime-gaps-short-intervals/bounded-gaps-between-primes/frequently-nth-prime-add-sub-le-of-exist.md)).

## Depends on

- [Prime gap](../../prime-gaps-short-intervals/prime-gaps/prime-gap.md)

## Proof depends on

- [Prime gap](../../prime-gaps-short-intervals/prime-gaps/prime-gap.md)
- [Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights](gpy-one-dimensional-sieve-weights.md)
- [Admissible finite sets of integers](../../prime-patterns/hardy-littlewood-prime-tuples-conjecture/is-admissible-finset.md)
- [Bombieri–Vinogradov theorem](../../primes-in-progressions/bombieri-vinogradov-theorem/bombieri-vinogradov.md)
- [GPY detection principle over dyadic ranges](../gpy-maynard-sieve/infinite-lt-prime-shift-count-of-eventua.md)

## Expansion

Break the proof into: (1) evaluating the GPY normalization sum $\sum_{N < n \le 2N} \Lambda_R(n; \mathcal{H}, \ell)^2 \sim \frac{\mathfrak{S}(\mathcal{H})}{(k + 2\ell)!} \binom{2\ell}{\ell} N (\log R)^{k + 2\ell}$ for $R \le N^{1/2 - \varepsilon}$ and any fixed admissible $k$-tuple $\mathcal{H}$ (GPY 2009, Proposition 1); (2) evaluating the prime-weighted sum $\sum_{N < n \le 2N} \theta(n + h_0) \Lambda_R(n; \mathcal{H}, \ell)^2$ for $h_0 \in \mathcal{H}$ (and for $h_0 \notin \mathcal{H}$, $1 \le h_0 \le H$) using the Bombieri–Vinogradov theorem at level $R^2 \le N^{1/2 - \varepsilon}$ (so $R = N^{1/4 - \varepsilon/2}$), obtaining the ratio $\frac{2k}{k + 2\ell + 1} \cdot \frac{2\ell + 1}{\ell + 1} \cdot \frac{\log R}{\log N}$ on shifts inside $\mathcal{H}$ plus an extra positive contribution from shifts $h_0 \in [1, H] \setminus \mathcal{H}$; (3) averaging over all $k$-element subsets $\mathcal{H} \subset [1, H]$ with $H = \eta \log N$ via Gallagher's singular-series average $\sum_{\mathcal{H} \subset [1, H]} \mathfrak{S}(\mathcal{H}) \sim H^k$; and (4) choosing $k \to \infty$ and $\ell \sim \sqrt{k}/2$ so that the combined ratio exceeds $1$ for every fixed $\eta > 0$, forcing at least two primes in $(n, n + \eta\log N]$ for infinitely many $n$.

## Sources

- D. A. Goldston, J. Pintz, and C. Y. Yıldırım, *Primes in tuples I*, [Ann. of Math. (2) 170 (2009), no. 2, 819–862](https://doi.org/10.4007/annals.2009.170.819), Theorem 2, p. 821.
