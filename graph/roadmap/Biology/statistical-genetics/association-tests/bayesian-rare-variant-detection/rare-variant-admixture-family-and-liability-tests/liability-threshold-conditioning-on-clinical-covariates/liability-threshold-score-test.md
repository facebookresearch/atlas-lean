# Liability threshold score test

Extend the [liability threshold model](posterior-mean-residual-liability.md) by a genotype effect, $\varepsilon = \gamma g + e$ with $e \sim N(0,1)$, so that individual $i$ with mean-centered genotype $g_i$ and covariates $t_i$ is a case with probability $\Phi(\mu(t_i) + \gamma g_i)$. For independent individuals the prospective log-likelihood is

$$\ell(\gamma) = \sum_{i:\, z_i = 1} \log \Phi(\mu_i + \gamma g_i) + \sum_{i:\, z_i = 0} \log\big(1 - \Phi(\mu_i + \gamma g_i)\big), \qquad \mu_i = \mu(t_i),$$

with the covariate parameters $(c, m)$ fixed at values estimated from external prevalence data.

**Proposition.** The score at $\gamma = 0$ is

$$U = \ell'(0) = \sum_i g_i\, \hat\varepsilon_i, \qquad \hat\varepsilon_i = \mathbb{E}[\varepsilon_i \mid z_i, t_i]\big|_{\gamma = 0},$$

the genotype-weighted sum of posterior mean residual liabilities. Under $H_0: \gamma = 0$, $\mathbb{E}[\hat\varepsilon_i \mid t_i] = 0$, so $U$ has mean zero conditionally on the genotypes and covariates; with $\widehat{\operatorname{Var}}(U) = S_{gg}\, S_{\hat\varepsilon\hat\varepsilon} / n$, where $S_{xy} = \sum_i (x_i - \bar x)(y_i - \bar y)$ and $n$ is the sample size, $U^2 / \widehat{\operatorname{Var}}(U)$ equals $n$ times the squared sample correlation between $g$ and $\hat\varepsilon$ (the LT statistic) whenever $S_{gg} > 0$ and $S_{\hat\varepsilon\hat\varepsilon} > 0$. For a sequence of such samples, of sizes $2, 3, 4, \dots$, with the genotypes and covariates fixed in each, if $V = \sum_i \operatorname{Var}(g_i \hat\varepsilon_i) > 0$, the Lindeberg condition $V^{-1} \sum_i \mathbb{E}\big[(g_i \hat\varepsilon_i)^2\, \mathbf{1}\{|g_i \hat\varepsilon_i| > \delta \sqrt{V}\}\big] \to 0$ holds for every $\delta > 0$, and $\widehat{\operatorname{Var}}(U) / V \to 1$ in probability, then $U^2 / \widehat{\operatorname{Var}}(U)$ converges in distribution to $\chi^2_1$ under $H_0$.

## Remarks

The source's claims beyond the statement above. The Score statistic has the right distribution under the null (Methods, "Association test using posterior mean value of underlying quantitative trait"), and every statistic is $\chi^2$ with one degree of freedom (Table 2 caption).

## Sources

- N. Zaitlen, S. Lindström, B. Pasaniuc et al., "Informed conditioning on clinical covariates increases power in case-control association studies", PLoS Genetics 8 (2012), e1003032, Methods "Association test using posterior mean value of underlying quantitative trait" (score-test equivalence) and Results "False-positive rate and correct null distribution", <https://doi.org/10.1371/journal.pgen.1003032>, PMCID PMC3493452.
