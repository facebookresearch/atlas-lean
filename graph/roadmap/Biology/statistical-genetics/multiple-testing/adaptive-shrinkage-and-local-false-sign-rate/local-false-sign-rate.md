# Local false discovery rate and local false sign rate

Let $J,K$ be nonnegative integers, $\sigma_0=0<\sigma_1<\cdots<\sigma_K$ a finite scale grid, and $\hat\pi$ any nonnegative vector with $K+1$ entries summing to $1$. Use the [adaptive shrinkage posterior](adaptive-shrinkage-unimodal-mixture-model.md) with these scales and weights for each real observation $\hat\beta_j$ and positive standard error $\hat s_j$. No likelihood-maximization or dense-grid assumption is imposed. Define for each effect $j$ the **local false discovery rate**

$$\mathrm{lfdr}_j = \Pr(\beta_j = 0 \mid \hat\beta_j, \hat s_j, \hat\pi),$$

and the **local false sign rate**

$$\mathrm{lfsr}_j = \min\big[\Pr(\beta_j \ge 0 \mid \hat\beta_j, \hat s_j, \hat\pi),\ \Pr(\beta_j \le 0 \mid \hat\beta_j, \hat s_j, \hat\pi)\big],$$

the posterior probability of getting the sign of $\beta_j$ wrong if forced to declare it positive or negative. Here each posterior given $(\hat\beta_j, \hat s_j)$ is assumed to be a probability measure. Then, for every $j$,

$$\mathrm{lfdr}_j \le \mathrm{lfsr}_j \le \tfrac12 + \tfrac12\,\mathrm{lfdr}_j .$$

For a nonempty set $\Gamma \subseteq \{1, \dots, J\}$ of effects whose signs are declared, declaring $\beta_j$ positive errs with posterior probability $\Pr(\beta_j \le 0 \mid \hat\beta_j, \hat s_j, \hat\pi)$ and declaring it negative with $\Pr(\beta_j \ge 0 \mid \hat\beta_j, \hat s_j, \hat\pi)$. The mean $\frac{1}{|\Gamma|}\sum_{j\in\Gamma}\mathrm{lfsr}_j$ is at most the mean posterior sign-error probability over $\Gamma$ of every choice of declarations, and some choice attains it.

## Sources

- M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294, <https://doi.org/10.1093/biostatistics/kxw041> (PMC5379932). Section 2, Equations (2.1)–(2.8). The source defines lfdr and lfsr (Equations (2.6) and (2.7)), notes $\mathrm{lfdr} \le \mathrm{lfsr}$, and uses the mean lfsr over $\Gamma$ (Equation (2.8)) as an estimate of the proportion of sign errors; the upper bound and the optimality of the mean lfsr over sign declarations are derived here.
