# BayesA and BayesB marker-effect priors

**Definition.** Write $\chi^{-2}(\nu, s^2)$ for the scaled inverse chi-square law, the law of $\nu s^2/W$ where $W$ has the gamma law with shape $\nu/2$ and rate $1/2$. For $\pi \in \mathbb{R}$ the variance prior is

$$\pi\,\delta_0 + (1 - \pi)\,\chi^{-2}(\nu, s^2),$$

with each weight replaced by $0$ when it is negative; $\pi = 0$ gives BayesA, and $0 \le \pi \le 1$ the BayesB spike and slab. For segments $j = 1, \dots, m$ of sizes $d_j$, the *marker-effect prior* is the product over $j$ of the joint laws of $(\sigma_j^2, g_j)$ in which $\sigma_j^2$ follows the variance prior and, given $\sigma_j^2 = v$, $g_j \sim N(0, v I_{d_j})$.

## Sources

- T. H. E. Meuwissen, B. J. Hayes and M. E. Goddard, "Prediction of total genetic value using genome-wide dense marker maps", Genetics 157 (2001), 1819–1829, <https://doi.org/10.1093/genetics/157.4.1819> (PMC1461589).
