# Sampling variance of single-SNP genetic relationships

Let $D_s$ ($s = 1, \dots, M$) be identity-by-descent models of $M$ SNPs for the same individuals on one probability
space, SNP $s$ having allele frequency $p_s \in (0, 1)$, allele counts $x_{is} \in \{0, 1, 2\}$ and inbreeding
coefficients $F_{is}$, and let $W$ be the standardized genotype matrix, $W_{is} = (x_{is} - 2p_s)/\sqrt{2p_s(1 - p_s)}$.
Let $j$, $k$ be individuals that are not inbred at any SNP ($F_{js} = F_{ks} = 0$, so that $x_{js}$ and $x_{ks}$ are
$\mathrm{Binomial}(2, p_s)$) and whose allele counts $x_{js}$ and $x_{ks}$ are independent at every SNP $s$. Then

1. at every SNP $s$, the off-diagonal single-SNP relationship $W_{js} W_{ks}$ has mean $0$ and variance $1$;
2. at every SNP $s$, the naive diagonal single-SNP relationship $W_{js}^2$ has mean $1$ and variance
   $\dfrac{1 - 2p_s(1 - p_s)}{2p_s(1 - p_s)}$, and $\dfrac{1 - 2p(1 - p)}{2p(1 - p)}$ tends to $+\infty$ as $p$ tends to $0$
   from above and as $p$ tends to $1$ from below;
3. at every SNP $s$, the GCTA diagonal estimator of $j$,

    $$\tilde A_{js} = 1 + \frac{x_{js}^2 - (1 + 2p_s)x_{js} + 2p_s^2}{2p_s(1 - p_s)},$$

   has mean $1$ and variance $1$;
4. if the pairs $(x_{js}, x_{ks})$ of different SNPs are pairwise independent, the genetic relationship
   $\frac{1}{M}\sum_s W_{js} W_{ks}$ and the average $\frac{1}{M}\sum_s \tilde A_{js}$ both have variance $1/M$ (for $M = 0$
   both sides are $0$, by the convention $x / 0 = 0$).

## Sources

- J. Yang, B. Benyamin, B. P. McEvoy et al., "Common SNPs explain a large proportion of the heritability for human height", *Nature Genetics* 42 (2010), 565–569, <https://doi.org/10.1038/ng.608> (PMC3232052). Online Methods, the variances stated before equation [5], equation [5] and equation [6].
