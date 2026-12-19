# Shared recombination endpoints in coalescent IBD simulation

Work at a focal position on a chromosome, in a population of constant haploid size $N$, with time measured in units of $N$ generations, the time scale of [Kingman's coalescent](../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md).

**Segment lengths.** Let a lineage descend from an ancestor $m = Nt \ge 1$ generations ago, $m$ a natural number. In meiosis $i = 1, \dots, m$ let $D_i$ and $E_i$ be the distances (in Morgans) from the focal position to the first crossover on its right and on its left, and assume that these $2m$ distances are independent and exponential with rate $1$, the law of the first point of a rate-one Poisson process of crossovers. Then the distance $R = \min_i D_i$ to the first crossover on the right, and the length $W = L + R$ of the segment overlapping the focal position, where $L = \min_i E_i$, satisfy

$$\Pr(R > w) = e^{-Ntw}, \qquad \Pr(W > w) = e^{-Ntw}\,(1 + Ntw), \qquad w \ge 0.$$

**Coalescent times.** With $n$ sampled haploids and Kingman holding times $T_l$, the time $T^+_{n:k} = \sum_{l=k}^{n} T_l$ until only $k-1$ lineages remain satisfies, for $2 \le k \le n$,

$$\mathbb E[T^+_{n:k}] = \sum_{l=k}^{n} \binom{l}{2}^{-1} = 2\Bigl(\frac{1}{k-1} - \frac1n\Bigr).$$

**Merging of endpoints.** Let haplotypes $a, b$ coalesce into ancestor $c$ at time $u$ and $c$ coalesce with another lineage into $e$ at time $u + v$. If the right endpoints accumulated on the branches are independent with $R_{a,c}, R_{b,c} \sim \mathrm{Exp}(u)$ and $R_{c,e} \sim \mathrm{Exp}(v)$, where $u, v > 0$, then $a$ and $b$ carry the same endpoint above $c$ (the shared branch has the first crossover) with probability

$$\Pr\bigl(\min(R_{a,c}, R_{b,c}, R_{c,e}) = R_{c,e}\bigr) = \frac{v}{2u + v}.$$

If $u = 0$, the branches below $c$ carry no crossover: as distances in $[0, \infty]$, $R_{a,c} = R_{b,c} = \infty$ almost surely, and then the minimum is $R_{c,e}$ with probability $1$, whatever $R_{c,e}$. Setting $u/2 = \mathbb E[T^+_{n:(k+1)}]$ and $v/2 = \mathbb E[T^+_{n:(j+1)}] - \mathbb E[T^+_{n:(k+1)}]$ with $1 \le j < k \le n$, the ratio satisfies $\dfrac{v}{2u + v} = \dfrac{1 - j/k}{1 + j/k - 2j/n} = \dfrac{(k-j)n}{nk + nj - 2kj}$; moreover $u = 0$ when $k = n$, and the ratio equals $1$ when $j = 1$ and $k = n$. For any family of triples $1 \le j < k \le n$ along which $j/k \to 0$, $\dfrac{(k-j)n}{nk + nj - 2kj} \to 1$.

**Cost of deep coalescences.** Let $B_0, B_1, \dots$ be random sizes with $B_0 = n$ almost surely and, given $B_{i-1} = m$, $B_i \sim \mathrm{Binomial}(m, 1/2)$ for every $i \ge 1$ (the subtree sizes under random halving). Then for every $j \ge 1$, $\mathbb E[B_j(B_{j-1} - B_j)] = n(n-1)\,2^{-2j}$. If such sizes are given for every $n$, on probability spaces that may depend on $n$, then for every depth $j_n$ with $1 \le j_n \le J$ for all large $n$ and a fixed $J$, and every sequence $c_n$ that is bounded for large $n$, writing $X_n = B_{j_n}(B_{j_n-1} - B_{j_n})$,

$$\lim_{n \to \infty} \frac{\mathbb E[X_n] + c_n \operatorname{Var}(X_n)^{1/2}}{n^2/2^{2j_n}} = 1.$$

## Sources

- S. D. Temple, S. R. Browning, E. A. Thompson, "Fast simulation of identity-by-descent segments", *Bulletin of Mathematical Biology* (2025), Sections on pruning, merging and the number of comparisons (Eqs. (6)–(8), Proposition 1, Theorem 1 with Eqs. (9)–(12)), <https://doi.org/10.1007/s11538-025-01464-8> (PMC12102126).
