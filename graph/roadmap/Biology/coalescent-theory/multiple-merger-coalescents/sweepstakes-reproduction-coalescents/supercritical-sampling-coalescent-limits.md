# Coalescent limits of supercritical sampling with heavy-tailed potential offspring

**Model (Schweinsberg's supercritical sampling).** A haploid panmictic population of constant size $N$ evolves in discrete, non-overlapping generations by the [supercritical sampling model](supercritical-sampling.md). In each generation the $N$ current individuals produce i.i.d. numbers $X_1, \dots, X_N$ of *potential offspring*, with law $p$ on $\{0, 1, 2, \dots\}$, and $S_N = X_1 + \cdots + X_N$. If $S_N \ge N$, then $N$ of the potential offspring are sampled uniformly without replacement to form the next generation; otherwise the population is unchanged. For $N≥2$ let $c_N$ be the probability that two given individuals of a generation have the same parent, with $c_N=0$ for $N≤1$. Let $\xi^{n,N}$ be the ancestral process of a sample of $n$ individuals: the Markov chain on partitions of $[n]$, two individuals being in one block when they have the same ancestor, started from the partition into singletons at generation $0$. The transition of a partition with more than $N$ blocks leaves it unchanged. When a denominator is zero the quotient is set to zero, in particular the observation generation is $0$ when $c_N=0$. Assume $\mathbb{E}X_1 > 1$, the mean being taken in $[0, \infty]$, and, for fixed $\alpha, C > 0$,

$$\lim_{x \to \infty} x^{\alpha}\, \mathbb{P}(X_1 \ge x) = C .$$

**Theorem.** As $N \to \infty$:

1. if $\alpha \ge 2$, then for all times $0 \le t_0 \le \cdots \le t_k$ the [finite-dimensional distributions](../kingman-limit-of-cannings-models/chain-fdd.md) of $\xi^{n,N}$ at the generations $\lfloor t_i / c_N \rfloor$ converge to those of [Kingman's $n$-coalescent](../kingman-limit-of-cannings-models/kingman-fdd.md), started from singletons, at the times $t_i$;
2. if $1 \le \alpha < 2$, then with the same observation times and singleton initial state, the finite-dimensional distributions converge to those of the Beta$(2-\alpha, \alpha)$-coalescent, the [$\Lambda$-coalescent](../../coalescents/lambda-fdd.md) with $\Lambda(dx) = B(2-\alpha,\alpha)^{-1} x^{1-\alpha}(1-x)^{\alpha-1}\,dx$ on $[0,1]$;
3. if $0 < \alpha < 1$, then, with time measured in generations, for all generations $m_0 \le \cdots \le m_k$ the finite-dimensional distributions of $\xi^{n,N}$ at the generations $m_i$ converge to those of the discrete-time [Poisson–Dirichlet$(\alpha, 0)$-coalescent](transition-matrix.md), started from singletons, at the same generations. Its linked transition law allows simultaneous multiple mergers: from $b\ge1$ blocks, a given collision of $r$ groups of sizes $k_1, \dots, k_r \ge 2$ with $s = b - \sum_i k_i$ untouched blocks has probability

    $$p_{b;k_1,\dots,k_r;s} = \frac{\alpha^{r+s-1}(r+s-1)!}{(b-1)!} \prod_{i=1}^{r} (k_i - 1 - \alpha)_{k_i - 1},$$

    where $(x)_m = x(x-1)\cdots(x-m+1)$, so $(k_i - 1 - \alpha)_{k_i - 1} = (1-\alpha)(2-\alpha)\cdots(k_i-1-\alpha)$;
4. on the order of $c_N$: if $\alpha < 1$, $1/c_N$ converges to some $c > 0$; if $\alpha = 1$, $(1/c_N)/\log N$ converges to some $c > 0$; if $1 < \alpha < 2$, $(1/c_N)/N^{\alpha-1}$ converges to some $c > 0$; if $\alpha = 2$, there is $A > 0$ with $c_N \ge A \log N / N$ for all $N \ge 2$; and if $\alpha > 2$, $(1/c_N)/N$ converges to some $c > 0$ and there is $A > 0$ with $c_N \ge A / N$ for all $N \ge 2$;
5. with $(x)_2 = x(x-1)$, the ratio of $c_N$ to

    $$\mathbb{E}\!\left[\sum_{i=1}^{N} \frac{(X_i)_2}{S_N^2}\, \mathbf{1}\{S_N \ge N\}\right] = N\, \mathbb{E}\!\left[\frac{(X_1)_2}{S_N^2}\, \mathbf{1}\{S_N \ge N\}\right]$$

    tends to $1$.

## Sources

- J. Schweinsberg, "Coalescent processes obtained from supercritical Galton–Watson processes", Stochastic Processes and their Applications 106 (2003), Theorem 4 and Lemmas 6, 13, 16, <https://doi.org/10.1016/S0304-4149(03)00028-0>. The source's model leaves the case $S_N < N$ arbitrary (p. 113), which by its Lemma 5 does not affect its results when $\mathbb{E}X_1 > 1$. For item 4 it proves the limits for $\alpha < 2$ (proof of Theorem 4(d), p. 137, and Lemmas 16 and 13), only the lower bound $c_N \ge A \log N / N$ for $\alpha = 2$ (Lemma 10), and the lower bound $c_N \ge A/N$ for $\alpha > 2$ (Lemma 6, Eq. (18)); item 5 is Lemma 6, Eq. (17). Its Eqs. (13) and (79) print the factor $(k_i - \alpha)_{k_i}$ in place of $(k_i - 1 - \alpha)_{k_i - 1}$; item 3 has the factor of its Eqs. (73) and (78).
- B. Eldon, "Gene genealogies in haploid populations evolving according to sweepstakes reproduction", Bulletin of Mathematical Biology 88 (2026), article 166, <https://doi.org/10.1007/s11538-026-01736-x>. Numbering as in the preprint arXiv:2601.09537v2, <https://arxiv.org/abs/2601.09537v2>: Definition 2.8 (the population is unchanged when $S_N < N$) and Eq. (14), Definition 2.6 and Eq. (12) (the Poisson–Dirichlet$(\alpha,0)$ transition probability, which corrects the form quoted in its Remark 2.7), Theorem 2.9 and Eqs. (15)–(16).
- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, <https://arxiv.org/abs/0909.3985>: Section 3.2.1, proof of Theorem 3.8, Case 1, p. 82 of the preprint arXiv:0909.3985v1, which states the limit for $\alpha > 2$ in item 4 without proof.
