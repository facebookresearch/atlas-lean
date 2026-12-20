# Poisson sampling model of single-cell counts

An experiment sequences $n_{\mathrm{cells}} \ge 1$ cells at depth $n_{\mathrm{reads}} > 0$, the expected number of reads (unique molecular identifier counts) per cell, and $B = n_{\mathrm{cells}}\, n_{\mathrm{reads}}$ is its sequencing budget. There are $G \ge 1$ genes. Cell $c \in \{1, \dots, n_{\mathrm{cells}}\}$ has a relative expression vector $X_c = (X_{c1}, \dots, X_{cG})$ in the probability simplex ($X_{cg} \ge 0$ and $\sum_{g} X_{cg} = 1$) and a size factor $\gamma_c > 0$. Given a law $P_X$ on the simplex, the Poisson sampling model is the joint law of $X_1, \dots, X_{n_{\mathrm{cells}}}$ and of the count matrix $Y = (Y_{cg})$ in which

- $X_1, \dots, X_{n_{\mathrm{cells}}}$ are independent with law $P_X$, and
- given $X_1, \dots, X_{n_{\mathrm{cells}}}$, the counts $Y_{cg}$ are independent, with $Y_{cg}$ Poisson of mean $\gamma_c\, n_{\mathrm{reads}}\, X_{cg}$.

The size factors $\gamma_c$ and the depth $n_{\mathrm{reads}}$ are fixed and known; only $Y$ is observed, and $P_X$ is unknown. A count of mean $0$ is $0$ almost surely. The marginal law $P_{X_g}$ of $X_{cg}$ is a law on $[0, 1]$. Its $k$-th moment is $M_{k,g} = \mathbb{E}[X_{cg}^k]$ for an integer $k \ge 1$, and, when $G \ge 2$, for two genes $g_1 \ne g_2$ the first pairwise moment is $M_{11,g_1g_2} = \mathbb{E}[X_{cg_1} X_{cg_2}]$.

## Remarks

The source's claims beyond the statement above. In the source the size factors are drawn independently from an unknown law with mean $1$, independently of the expression vectors, and are then treated, like $n_{\mathrm{reads}}$, as known quantities (Supplementary Note 1, Eqs. (5) and (6), and Section 1.2); fixing them, as this page does, is the source's conditional reading and is this page's convention. The source obtains the independent Poisson counts from a hierarchical model in which the total number of reads of cell $c$ is Poisson of mean $\gamma_c n_{\mathrm{reads}}$ and each read goes to gene $g$ with probability $X_{cg}$ (Supplementary Note 1, Section 1.1). It reads $n_{\mathrm{reads}}$ as the expected rather than the realized average number of reads per cell (Supplementary Note 1, footnote to Section 1.1).

## Depends on

- [Poisson law as a probability measure](../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Proof depends on

None.

## Sources

- M. J. Zhang, V. Ntranos, D. Tse, "Determining sequencing depth in a single-cell RNA-seq experiment", Nature Communications 11 (2020) 774, Results, Eq. (2), and Supplementary Information, Supplementary Note 1, Sections 1.1 and 1.2, Eqs. (4) to (6), pp. 24 to 25, Supplementary Note 2, Eq. (8), p. 26, and Supplementary Note 5, Section 5.1, Eq. (45), p. 34, <https://doi.org/10.1038/s41467-020-14482-y>.
