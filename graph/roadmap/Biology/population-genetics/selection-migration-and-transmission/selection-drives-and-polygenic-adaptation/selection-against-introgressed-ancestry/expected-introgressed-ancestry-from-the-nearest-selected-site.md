# Expected introgressed ancestry from the nearest selected site

**Model.** Fix a neutral site and the $I$ exons around it, ordered by distance (exon $0$ the nearest); exon $i$ has length $l_i$ base pairs and recombination fraction $r_i \in [0, \tfrac12]$ to the site. A neutral allele is introgressed at frequency $p_0 \in [0,1]$, the selection coefficient satisfies $0 \le s < 1$, and each exon holds a selected site independently with probability $\mu l_i \in [0,1]$ (the [law](../../../../../Combinatorics/probabilistic-combinatorics/janson-s-inequalities/random-subset-law.md) of the indicators of the selected exons). Assume that only the [nearest](../../../../../Combinatorics/probabilistic-combinatorics/janson-s-inequalities/first-elem.md) selected exon matters: when it is exon $i$, the frequency of the allele after $t$ generations is the one the [single-pulse gene flow model](gene-flow-factor-after-a-single-admixture-pulse.md) gives with recombination fraction $r_i$, for the autosomal factor $f$ or the X-linked factor $f_X$; when no exon holds a selected site, it is $p_0$. Then:

1. Exon $i$ is the nearest selected exon with probability $\mu l_i\prod_{j<i}(1 - \mu l_j)$, and no exon holds a selected site with probability $\prod_j(1 - \mu l_j)$.
2. For every $t$, the expected frequency at the site is $p_0\,g$, with the [nearest-site factor](../nearest-site-factor.md)

    $$g = \sum_{i=0}^{I-1}\mu l_i\prod_{0\le j<i}(1 - \mu l_j)\;f(r_i, s, t) + \prod_{j=0}^{I-1}(1 - \mu l_j),$$

    with an empty sum equal to $0$ and an empty product equal to $1$, built from the [autosomal factor](../gene-flow-factor.md) $f$ on an autosome and from the [X-linked factor](../gene-flow-factor-x.md) $f_X$ on the X chromosome.
3. **Least-squares fit.** Take $n \ge 1$ sites with observed introgressed-allele frequencies $p_{\ell,n}$, exons of lengths $l_{\ell i}$ and recombination fractions $r_{\ell i} \in [0, \tfrac12]$ at each site $\ell$, a time $t$, parameters $s' \in [0,1)$ and $\mu'$ with every $\mu' l_{\ell i} \in [0,1]$, and either factor. A real number $p$ minimizes the [residual sum of squares](../rss.md)

    $$\mathrm{RSS}(p) = \sum_{\ell=1}^{n}\bigl(p_{\ell,n} - p\,g_\ell\bigr)^2$$

    if and only if it is the [explicit minimizer](../p0-min.md)

    $$p_{0,\min} = \frac{\sum_\ell p_{\ell,n}\,g_\ell}{\sum_\ell g_\ell^2},$$

    where $g_\ell$ is the above factor for site $\ell$ at $(s',\mu')$.

## Sources

- I. Jurić, S. Aeschbacher and G. Coop, "The strength of selection against Neanderthal introgression", PLoS Genetics 12 (2016), e1006340, Methods ("Model", Equations 1–5; "Inference procedure", Equations 6–7), <https://doi.org/10.1371/journal.pgen.1006340> (PMC5100956).
