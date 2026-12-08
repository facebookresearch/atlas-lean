# Bolthausen–Sznitman minimal clade size: exact law

This page gives the exact distribution of the minimal clade size of a uniformly chosen individual in the Bolthausen–Sznitman $n$-coalescent for a fixed sample size $n$. The distribution is written through the number of tables of a Chinese restaurant process.

Let $X_n$ be the [minimal clade size](minimal-clade-size-is-a-uniform-chinese-restaurant-table.md) of a uniformly chosen individual in the Bolthausen–Sznitman $n$-coalescent, $n \ge 2$. This is the size of the block that contains the chosen individual at the first coalescence event in which that individual takes part. For $m \ge 1$ let $\mathrm{CRP}(m)$ be the standard Chinese restaurant process with $m$ customers. Customer 1 sits at table 1. Customer $i$ sits directly to the left of one of the $i-1$ seated customers or at a new table, and each of these $i$ places has probability $1/i$. Let $K_m$ be the number of occupied tables of a $\mathrm{CRP}(m)$, and set $K_0 = 0$.

**Lemma (Freund–Siri-Jégousse, representation (c)).** Let $B_1, B_2, \dots$ be independent Bernoulli variables with $P(B_i = 1) = 1/i$. For $j \in \{1,\dots,n-1\}$,

$$P(X_n = j+1) = \frac{1}{j}\, E\Big(\frac{1}{1 + K_{n-1-j}}\Big) = \frac{1}{j}\, E\Big(\frac{1}{1 + \sum_{i=1}^{n-1-j} B_i}\Big).$$

In particular $P(X_n = n) = 1/(n-1)$. Equivalently, with $\Delta(m,k)$ the compositions $(n_1,\dots,n_k)$ of $m$ into $k$ positive parts, for $1 \le j < n-1$

$$P(X_n = j+1) = \frac{1}{j} \sum_{k=1}^{n-1-j} \frac{1}{(k+1)!} \sum_{\Delta(n-1-j,k)} \frac{1}{n_1 \cdots n_k}.$$

## Depends on

- [Minimal clade size is a uniform Chinese restaurant table](minimal-clade-size-is-a-uniform-chinese-restaurant-table.md)

## Proof depends on

- [Minimal clade size is a uniform Chinese restaurant table](minimal-clade-size-is-a-uniform-chinese-restaurant-table.md)

## Expansion

Since $X_n - 1$ is a uniformly chosen table of a $\mathrm{CRP}(n-1)$, $P(X_n = j+1) = E(A^{(n-1)}_j / K_{n-1})$ where $A^{(n-1)}_j$ counts tables with $j$ customers. Fixing one table of size $j$ and seating the remaining $n-1-j$ customers exchangeably gives the factor $1/j$ times $E(1/(1+K_{n-1-j}))$. The number of cycles of a uniform permutation of $m$ elements is a sum of independent Bernoulli$(1/i)$ variables, $i = 1,\dots,m$ (Feller coupling), which gives the second expression and an efficient recursion.

## Sources

- F. Freund and A. Siri-Jégousse, *Minimal clade size in the Bolthausen–Sznitman coalescent*, *Journal of Applied Probability* 51 (2014), 657–668, <https://doi.org/10.1239/jap/1409932665>; preprint arXiv:1301.2908, <https://doi.org/10.48550/arXiv.1301.2908>. Lemma 2.3 b) and c), Section 2.
