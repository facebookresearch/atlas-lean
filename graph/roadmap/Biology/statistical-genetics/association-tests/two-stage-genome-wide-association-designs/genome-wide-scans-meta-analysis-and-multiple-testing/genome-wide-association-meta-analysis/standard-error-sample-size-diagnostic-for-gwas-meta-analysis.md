# The standard-error versus sample-size diagnostic for GWAS meta-analysis

**Setting.** Studies $k = 1, \dots, s$ each report, for variants $j = 1, \dots, m$ ($m \ge 1$), a least-squares effect estimate of a quantitative phenotype on a genotype. Study $k$ has a sample size $N_k \ge 1$, and variant $j$ is analysed in $n_{kj}$ individuals, $1 \le n_{kj} \le N_k$, with $n_{kj} = N_k$ for some $j$. For each $k$ and $j$: $x \in \mathbb R^{n_{kj}}$ is the genotype vector; $\mathcal V$ is a subspace of $\mathbb R^{n_{kj}}$ (the intercept and covariates) that contains the constant vector $(1, \dots, 1)$; $\tilde x = x - P_{\mathcal V} x$ is the genotype residualized on $\mathcal V$, assumed nonzero, and $q_{kj} = \sum_i \tilde x_i^2$. The phenotype vector is $Y = \mu + \varepsilon$ with a fixed vector $\mu$ and random errors $\varepsilon_i$ on a probability space, square integrable and uncorrelated, with common variance $\sigma_{e,kj}^2$; the fit $\hat Y \in \mathcal V$ and the estimate $\hat\beta_{kj}$ solve the normal equations, that is, $Y - \hat Y - \hat\beta_{kj}\, x$ is orthogonal to $\mathcal V$ and to $x$. Write $\mathrm{SE}_{kj} = \sqrt{\operatorname{Var}(\hat\beta_{kj})}$. Let $\mathrm{var}(X_{kj}) > 0$ be genotype variances, $\mathrm{var}(Y) > 0$ a phenotypic variance, $c > 0$ a reference constant and $0 \le \delta < 1$. With $\operatorname{med}$ the [midpoint median](../../../../../../Probability/nonparametric-survival/ordinal-scales-ranks-order-statistics-and-median/midpoint-median.md) over $j$, put

$$\operatorname{med}_k \mathrm{SE} = \operatorname{med}_j(\mathrm{SE}_{kj}), \qquad c_k = \operatorname{med}_j\Bigl(\frac{1}{\sqrt{\mathrm{var}(X_{kj})}}\Bigr), \qquad L = \frac{1-\delta}{(1+\delta)^2}, \qquad U = \frac{1+\delta}{(1-\delta)^2}.$$

A number $a$ is [within relative tolerance](relative-close.md) $\delta$ of $b$ when $(1-\delta)b \le a \le (1+\delta)b$. Study $k$ is *calibrated* if $c_k = c$ and, for every $j$, $\sigma_{e,kj}^2$ is within relative tolerance $\delta$ of $\mathrm{var}(Y)$, $q_{kj}$ of $n_{kj}\,\mathrm{var}(X_{kj})$, and $n_{kj}$ of $N_k$.

**Theorem.**

1. (Exact form.) For every $k$ and $j$, $\hat\beta_{kj} = \sum_i \tilde x_i Y_i / q_{kj}$ and

    $$\mathrm{SE}_{kj}^2 = \operatorname{Var}(\hat\beta_{kj}) = \frac{\sigma_{e,kj}^2}{\sum_{i=1}^{n_{kj}} \tilde x_i^2}.$$

2. (Hardy–Weinberg proportions.) For every genotype law $G$ at a biallelic locus, the [allele count](../../../bayesian-rare-variant-detection/allele-count.md) of a genotype drawn from the [offspring law](../../../../../population-genetics/hardy-weinberg-law/offspring.md) of $G$ has variance $2p(1-p)$, where $p$ is the smaller of the two [allele frequencies](../../../../../population-genetics/hardy-weinberg-law/gamete.md). Hence, if each $\mathrm{var}(X_{kj})$ is this variance for a genotype law $G_j$ with minor allele frequency $p_j$, then

    $$c_k = \operatorname{med}_j\Bigl(\frac{1}{\sqrt{2\,p_j(1 - p_j)}}\Bigr).$$

3. (Calibrated studies.) If study $k$ is calibrated, then for every $j$

    $$L\,\frac{\mathrm{var}(Y)}{N_k\,\mathrm{var}(X_{kj})} \le \mathrm{SE}_{kj}^2 \le U\,\frac{\mathrm{var}(Y)}{N_k\,\mathrm{var}(X_{kj})},$$

    and

    $$\sqrt L\, c \sqrt{\frac{\mathrm{var}(Y)}{N_k}} \le \operatorname{med}_k \mathrm{SE} \le \sqrt U\, c \sqrt{\frac{\mathrm{var}(Y)}{N_k}}, \qquad \frac{\sqrt{N_k}}{\sqrt U} \le \frac{c\sqrt{\mathrm{var}(Y)}}{\operatorname{med}_k \mathrm{SE}} \le \frac{\sqrt{N_k}}{\sqrt L},$$

    so the point $(\sqrt{N_k},\, 1/\operatorname{med}_k \mathrm{SE})$ lies in the band

    $$\frac{1}{c\sqrt{\mathrm{var}(Y)}}\,\frac{\sqrt{N_k}}{\sqrt U} \le \frac{1}{\operatorname{med}_k \mathrm{SE}} \le \frac{1}{c\sqrt{\mathrm{var}(Y)}}\,\frac{\sqrt{N_k}}{\sqrt L}$$

    around the line through the origin with slope $1/(c\sqrt{\mathrm{var}(Y)})$. If moreover $\delta = 0$, then $\operatorname{med}_k \mathrm{SE} = c\sqrt{\mathrm{var}(Y)/N_k}$, $c\sqrt{\mathrm{var}(Y)}/\operatorname{med}_k \mathrm{SE} = \sqrt{N_k}$ and the point lies on that line.

4. (Diagnostic.) If the point of study $k$ is outside the band, then $c_k \ne c$, or for some $j$ one of the three tolerances above fails.

## Sources

- T. W. Winkler, F. R. Day, D. C. Croteau-Chonka et al. (GIANT Consortium), "Quality control and conduct of genome-wide association meta-analyses", Nature Protocols 9 (2014), 1192–1212, "Meta-level QC (Steps 19–26): The SE-N plot (Steps 19–20)", Equations (1)–(2) and Table 3, <https://doi.org/10.1038/nprot.2014.071>, PMCID PMC4083217. The source states Equations (1) and (2) as approximations; the tolerance $\delta$, the bounds of item 3 and the contrapositive of item 4 are derived here.
