# Moving-average chromosomal expression profile

Let $y_{ig}$ be the normalized expression (for example $\log_2(\mathrm{TPM}+1)$) of gene $g$ in cell $i$, and let $\mu_g$ and $v_g$ be the mean and the mean squared deviation from it of that gene across a finite reference panel of normal tissue samples processed on the same scale, both dividing by the size of the panel; genes with $v_g = 0$ in the reference are excluded. Define the standardized expression

$$z_{ig} = \frac{y_{ig} - \mu_g}{\sqrt{v_g}}.$$

Order the genes by chromosome and start coordinate, writing $g_1, g_2, \dots, g_G$ for that order, and fix a window size $w \ge 1$; the source uses $w = 150$ genes. With $h = \lfloor (w-1)/2 \rfloor$, the inferred chromosomal profile of cell $i$ at the gene in position $t$ is the moving average over the $w$ consecutive genes from position $t - h$ to $t - h + w - 1$,

$$s_{i,t} = \frac{1}{w} \sum_{u = t - h}^{t - h + w - 1} z_{i,g_u},$$

at the positions whose window lies inside one chromosome, that is, those with $h \le t$ and $t - h + w \le$ the number of retained genes of that chromosome. The profile of cell $i$ at such a position is this average recentred by the mean of the averages over all valid positions of the cell. For odd $w$ the window is centred at $t$; for even $w$, such as the published $150$, it has one more gene after $t$ than before it.

## Related topics

- [Recenter moving Average](../../recenter-moving-average.md): for a finite panel of samples, the moving average at a sample minus the mean over the panel of the moving averages is the moving average of the values minus their panel means.
- [Expect centered Profile](../../expect-centered-profile.md): the mean of the recentred profile over the valid positions is zero.
- [Centered Profile add const](../../centered-profile-add-const.md): adding a constant at every rank leaves the profile unchanged.

## Sources

- Chung W, Eum HH, Lee HO, et al. Single-cell RNA-seq enables comprehensive tumour and immune cell profiling in primary breast cancer. *Nature Communications* 8:15081 (2017), Methods, "Copy number inference from RNA-seq data" and "Correlations between genomic CNVs and inferred CNVs"; locators follow the PubMed Central copy, <https://pmc.ncbi.nlm.nih.gov/articles/PMC5424158/>. DOI <https://doi.org/10.1038/ncomms15081>. The source standardizes against the reference with its standard deviation; the definition above uses the mean squared deviation with the panel size as divisor, and excludes the genes whose reference variance is zero.
