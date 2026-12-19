# Expected frequency spectrum and discovery curve of a variant-frequency histogram

Let a class of variant sites have population frequencies described by a **frequency histogram** $h$: a finite set $X \subset (0,1]$ and numbers $h(x) \ge 0$, where $h(x)$ is the number of sites whose non-reference allele has population frequency $x$. Sample $k$ alleles independently, so that a site of frequency $x$ is seen in $i$ of them with probability $\mathrm{bin}(x,k,i) = \binom{k}{i} x^i (1-x)^{k-i}$, independently across sites. Let $F_i$ be the number of sites observed in exactly $i$ of the $k$ alleles, $1 \le i \le k$ (the sample site frequency spectrum). Then:

1. **Expected spectrum.** $\mathbb E[F_i] = \sum_{x \in X} h(x)\,\mathrm{bin}(x,k,i)$.
2. **Discovery curve.** The expected number of distinct variants observed in a sample of $N$ alleles is

$$D(N) = \sum_{x \in X} h(x)\left(1 - (1-x)^N\right).$$

$D$ is nondecreasing and concave in $N$, with increments $D(N+1) - D(N) = \sum_x h(x)\,x(1-x)^N = \mathbb E[F_1^{(N+1)}]/(N+1)$, where $F_1^{(N+1)}$ is the number of singletons in a sample of $N+1$ alleles, and $D(N) \to \sum_x h(x)$ as $N \to \infty$.
3. **Limit of identifiability.** For $1 \le i \le k$, $\mathbb E[F_i] = \binom{k}{i}\sum_{t=0}^{k-i}\binom{k-i}{t}(-1)^t\, m_{i+t}$, so $\mathbb E[F_i]$ depends on $h$ only through the moments $m_j = \sum_x h(x) x^j$ for $i \le j \le k$, whereas $D(N) = \sum_{j=1}^N (-1)^{j+1}\binom{N}{j} m_j$ involves moments up to order $N$. Two histograms with the same first $k$ moments have the same expected spectrum for $1 \le i \le k$. For every $k$, there exist two such histograms whose discovery curves differ at some $N>k$.

## Sources

- J. Zou, G. Valiant, P. Valiant, K. Karczewski, S. O. Chan, K. Samocha, M. Lek, S. Sunyaev, M. Daly, D. G. MacArthur, "Quantifying unobserved protein-coding variants in human populations provides a roadmap for large-scale sequencing projects", Nature Communications 7 (2016), 13293, <https://doi.org/10.1038/ncomms13293> (PMC5095512), Methods, "UnseenEst algorithm".
