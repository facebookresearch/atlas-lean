# Same-trait score R² as scaled Daetwyler accuracy

This page is about a polygenic score estimated in a training sample and used to predict the same standardized trait in an independent target sample. It answers what proportion of the phenotypic variance the score explains, and how that proportion relates to the Daetwyler–Dudbridge accuracy for the genetic value.

Let $G = (G_1, \dots, G_m)$ be independent standardized markers ($\mathbb{E}G_i = 0$, $\operatorname{Var}G_i = 1$) and let $Y_1 = \sum_{i=1}^{m}\beta_{i1}G_i + E_1$ and $Y_2 = \sum_{i=1}^{m}\beta_{i2}G_i + E_2$ be the trait in the training and target samples, with errors independent of $G$. The genetic effects are regarded as fixed across samples but random over markers $i$, with mean zero, $\operatorname{Var}\beta_{i1} = \sigma_1^2$ and $\operatorname{cov}(\beta_{i1}, \beta_{i2}) = \sigma_{12}$. Effects are estimated in a training sample of size $n_1$ as $\hat\beta_{i1} = \beta_{i1} + \epsilon_{i1}$, with $\mathbb{E}\epsilon_{i1} = 0$ and $\operatorname{Var}\epsilon_{i1} = n_1^{-1}$, independent of the effects and of the target sample. In an independent target sample, form the polygenic score $\hat S = \sum_{i=1}^{m}\hat\beta_{i1}G_i$ using all markers. $R^2$ is the squared correlation between $\hat S$ and $Y_2$ over subjects of the target sample, the proportion of variance of $Y_2$ explained by the score. The trait is standardized, so $\operatorname{Var}(Y_2) = 1$, and $\sigma_g^2$ is its explained genetic variance, the proportion of its variance explained by the markers. The Daetwyler–Dudbridge accuracy $n_1\sigma_g^2/(n_1\sigma_g^2 + m)$ is the squared correlation between the score and the genetic value $\sum_{i}\beta_{i1}G_i$.

**Theorem.** For the same standardized trait in both samples ($\sigma_{12} = \sigma_1^2 = \sigma_g^2/m$, $\operatorname{Var}(Y_2) = 1$) the proportion of variance of $Y_2$ explained by the score is
$$R^2 = \frac{\sigma_g^4}{\sigma_g^2 + m/n_1} = \sigma_g^2\cdot\frac{n_1\sigma_g^2}{n_1\sigma_g^2 + m},$$
as an equality in the limit of a large number $m$ of markers and as an approximation for a finite number of markers, because the true effects are a sample from their random-effects distribution. This is the [Daetwyler–Dudbridge accuracy](accuracy-sq-eq-of-s2.md) multiplied by $\sigma_g^2$, since the score predicts the phenotype rather than the genetic value.

## Depends on

- [Cross-trait polygenic score: variance explained](cross-trait-polygenic-score-variance-explained.md)
- [Daetwyler–Dudbridge formula](accuracy-sq-eq-of-s2.md)

## Proof depends on

- [Cross-trait polygenic score: variance explained](cross-trait-polygenic-score-variance-explained.md)

## Sources

- F. Dudbridge, "Power and predictive accuracy of polygenic risk scores", PLoS Genetics 9 (2013), e1003348, Methods, "Quantitative model" (same trait in both samples, compared with Daetwyler et al.), <https://doi.org/10.1371/journal.pgen.1003348> (PMC3605113).
