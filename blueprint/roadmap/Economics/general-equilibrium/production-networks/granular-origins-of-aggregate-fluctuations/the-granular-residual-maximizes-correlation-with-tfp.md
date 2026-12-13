# The granular residual maximizes correlation with TFP

Consider $N$ firms with sales shares $s_i = S_i/Y > 0$ in the previous year. Productivity growth rates are $g_i = f + \gamma\hat A_i$, with $\gamma > 0$, a common factor $f$, and firm productivity shocks $\hat A_1, \dots, \hat A_N$ that are uncorrelated with common variance $\sigma^2 > 0$. TFP growth is $\hat\Lambda = \sum_{i=1}^Ns_i\hat A_i$. For the $K \le N$ largest firms, consider residuals $\Gamma' = \sum_{i=1}^Kw_ig_i$ with weights satisfying $\sum_{i=1}^Kw_i = 0$, not all zero. The *granular residual* is

$$\Gamma = \frac{\sum_{i=1}^KS_i\,(g_i - \bar g)}{\sum_{i=1}^KS_i}, \qquad \bar g = \frac1K\sum_{i=1}^Kg_i.$$

Assume $s_1, \dots, s_K$ are not all equal.

The granular weights are $w_i = (S_i - \bar S)/\sum_{j\le K}S_j$, where $\bar S$ is the mean of $S_1, \dots, S_K$: they sum to $0$ and are not all $0$, and $\Gamma = \sum_{i\le K}w_ig_i$. For every $w$ with $\sum_{i\le K}w_i = 0$ and $w \ne 0$, $\operatorname{corr}(\hat\Lambda, \Gamma') = \langle s_{1:K}, w\rangle/(\|w\|(\sum_{i\le N}s_i^2)^{1/2})$.

**Theorem.** Among such residuals, $\operatorname{corr}(\hat\Lambda, \Gamma')$ is maximized exactly by the positive multiples of $\Gamma$.

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 4.1, equations (35)–(39) and Definition 1; Appendix B, Lemma 1. Locators are to NBER Working Paper 15286 (August 2009), with page numbers as printed. Pages 16–17 and 37–38.
