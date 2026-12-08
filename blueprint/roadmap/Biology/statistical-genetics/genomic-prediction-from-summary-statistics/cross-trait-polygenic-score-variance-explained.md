# Cross-trait polygenic score: variance explained

This page is about a polygenic score built from effect estimates for one trait in a training sample and applied to a second trait in an independent target sample. It answers what the variance of the score is, what its covariance with the second trait is, and what proportion of the variance of that trait it explains.

Let $G = (G_1, \dots, G_m)$ be independent standardized markers ($\mathbb{E}G_i = 0$, $\operatorname{Var}G_i = 1$) and let two traits be

$$Y_1 = \sum_{i=1}^{m}\beta_{i1}G_i + E_1, \qquad Y_2 = \sum_{i=1}^{m}\beta_{i2}G_i + E_2,$$

with errors $E_1, E_2$ independent of $G$. The genetic effects $\beta_{ij}$ are regarded as fixed across samples but random over markers $i$, with $\mathbb{E}\beta_{ij} = 0$, $\operatorname{Var}\beta_{i1} = \sigma_1^2$, $\operatorname{Var}\beta_{i2} = \sigma_2^2$, $\operatorname{cov}(\beta_{i1}, \beta_{i2}) = \sigma_{12}$. Effects on $Y_1$ are estimated in a training sample of size $n_1$ as $\hat\beta_{i1} = \beta_{i1} + \epsilon_{i1}$, with $\mathbb{E}\epsilon_{i1} = 0$ and $\operatorname{Var}\epsilon_{i1} = n_1^{-1}$, independent of the effects and of the target sample. In particular $\mathbb{E}\hat\beta_{i1} = 0$, the condition under which the source states its moment formulas. The target-sample genotypes $G$ are independent of the effects $\beta_{ij}$ and of the estimates $\hat\beta_{i1}$. In an independent target sample, form the polygenic score $\hat S = \sum_{i=1}^{m}\hat\beta_{i1}G_i$ using all markers. $\operatorname{Var}(\hat S)$, $\operatorname{cov}(\hat S, Y_2)$ and $\operatorname{Var}(Y_2)$ are taken over subjects of the target sample, for the given effects and estimates. The proportion of variance of $Y_2$ explained by the score, $R^2_{\hat S, Y_2}$, is the squared correlation between $\hat S$ and $Y_2$.

**Theorem.** In this setting
$$\operatorname{Var}(\hat S) = m\,(\sigma_1^2 + n_1^{-1}), \qquad \operatorname{cov}(\hat S, Y_2) = m\,\sigma_{12},$$
as equalities in the limit of a large number $m$ of markers, and as approximations for a finite number of markers, because the true effects $\beta_{ij}$ are a sample from their random-effects distribution. So, to the same approximation, the proportion of variance of $Y_2$ explained by the score is
$$R^2_{\hat S, Y_2} = \frac{\operatorname{cov}(\hat S, Y_2)^2}{\operatorname{Var}(\hat S)\operatorname{Var}(Y_2)} = \frac{m\,\sigma_{12}^2}{(\sigma_1^2 + n_1^{-1})\operatorname{Var}(Y_2)}.$$

## Depends on

- [Effect-estimate model for polygenic score accuracy](prsmodel.md)

## Proof depends on

None.

## Expansion

Since the $G_i$ are independent with mean zero and unit variance and independent of the effects and estimates, for given effects and estimates $\operatorname{Var}(\hat S) = \sum_i\hat\beta_{i1}^2$ and $\operatorname{cov}(\hat S, Y_2) = \sum_i\hat\beta_{i1}\beta_{i2}$. Over the random-effects distribution, and since $\mathbb{E}\epsilon_{i1} = 0$ and the estimation error is independent of $\beta_{i2}$, $\sum_i\mathbb{E}[\hat\beta_{i1}^2] = m(\sigma_1^2 + n_1^{-1})$ and $\sum_i\mathbb{E}[\hat\beta_{i1}\beta_{i2}] = m\sigma_{12}$. For a finite sample of effects the sums are close to these values only approximately. The first equality for $R^2_{\hat S, Y_2}$ is the definition of a squared correlation. The paper extends these moments to scores restricted to markers with $P$-values in a window, using truncated-normal moments of $\hat\beta_{i1}$, and to binary traits through the liability-threshold model.

## Sources

- F. Dudbridge, "Power and predictive accuracy of polygenic risk scores", PLoS Genetics 9 (2013), e1003348, Methods, "Quantitative model", Eq. 7 (with Results, Eq. 2), <https://doi.org/10.1371/journal.pgen.1003348> (PMC3605113).
