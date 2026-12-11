# Log-normal empirical Bayes shrinkage of negative binomial dispersion

**Hierarchical model.** Let $Y_{gi}$ be the read count of gene $g$ in sample $i$ ($i = 1, \dots, n$), $k(i)$ the treatment group of sample $i$, and $s_i > 0$ a known normalizing factor (for example relative library size). With an unobserved expression rate $\theta_{gi}$,

$$Y_{gi} \mid \theta_{gi} \sim \mathrm{Poisson}(s_i\,\theta_{gi}), \qquad \theta_{gi} \sim \mathrm{Gamma}\big(\text{mean } \mu_{g,k(i)},\ \text{dispersion } \phi_g\big), \qquad \log\phi_g \sim \mathcal N(m_0, \tau^2),$$

where the gamma law has shape $1/\phi_g$. Marginally $Y_{gi}$ is negative binomial with mean $\nu_{gi} = \mu_{g,k(i)}\, s_i$ and dispersion $\phi_g$:

$$\Pr(Y_{gi} = y) = \frac{\Gamma(y + \phi_g^{-1})}{\Gamma(\phi_g^{-1})\, y!}\Big(\frac{1}{1 + \nu_{gi}\phi_g}\Big)^{1/\phi_g}\Big(\frac{\nu_{gi}\phi_g}{1 + \nu_{gi}\phi_g}\Big)^{y}, \qquad \mathrm{Var}(Y_{gi}) = \nu_{gi} + \phi_g\,\nu_{gi}^2,$$

so $\phi_g$ is the squared coefficient of variation of the biological variability.

**Shrinkage estimate.** Given the means, the conditional posterior of $\phi_g$ satisfies

$$\log p(\phi_g \mid Y_{g\cdot}, \nu_{g\cdot}) = \sum_{i=1}^{n}\Big[\log\Gamma(y_{gi} + \phi_g^{-1}) - \log\Gamma(\phi_g^{-1}) - \big(y_{gi} + \phi_g^{-1}\big)\log(1 + \nu_{gi}\phi_g) + y_{gi}\log\phi_g\Big] - \frac{(\log\phi_g - m_0)^2}{2\tau^2} - \log\phi_g + \mathrm{const}.$$

The estimate $\tilde\phi_g$ is its maximizer (posterior mode) after replacing $\nu_{gi}$ by the plug-in $\hat\nu_{gi} = s_i\,\hat\mu_{g,k(i)}$ with $\hat\mu_{g,k} = \frac{1}{n_k}\sum_{i : k(i) = k} y_{gi}/s_i$. Equivalently, $\tilde\phi_g$ maximizes a penalized pseudo-likelihood with penalty $\frac{(\log\phi_g - m_0)^2}{2\tau^2} + \log\phi_g$.

**Hyperparameters.** $m_0$ is estimated by the median of crude method-of-moments log-dispersions across genes; $\tau^2$ is estimated by the robust interquartile-range variance

$$\hat\tau^2 = \max\Big\{\big(\mathrm{IQR}(\log\hat\phi_g)/1.349\big)^2 - \bar S^2,\ c_0\Big\},$$

where $\log\hat\phi_g$ are the crude log-dispersions, $\bar S^2$ is the mean of the same IQR-based variance over pseudo-datasets simulated with the common dispersion $e^{\hat m_0}$, and $c_0 = 0.01$.

**Test.** For two groups the Wald statistic is

$$t_g = \frac{\hat\mu_{g,1} - \hat\mu_{g,2}}{\sqrt{\widehat{\mathrm{Var}}(\hat\mu_{g,1}) + \widehat{\mathrm{Var}}(\hat\mu_{g,2})}},$$

where without normalization ($s_i \equiv 1$) $\widehat{\mathrm{Var}}(\hat\mu_{g,1}) = (\hat\mu_{g,1} + \tilde\phi_g\,\hat\mu_{g,1}^2)/n_1$; significance is assessed with a local false discovery rate against an empirical null.

## Remarks

The source's claims beyond the statement above. Wu, Wang and Wu (2013), Section 5: "Note that the dispersion parameter estimates are shrunk more for genes with lower counts, as expected, since for those genes there is little information about $\phi$ in the data." Section 4, "Estimating hyper-parameters": "The estimation of $\tau^2$ is less straightforward as the sample variance of [the crude log-dispersions $\log\hat\phi_g$] overestimates $\tau^2$."

## Sources

- H. Wu, C. Wang, Z. Wu, "A new shrinkage estimator for dispersion improves differential expression detection in RNA-seq data", Biostatistics (2013), Section 3 (motivation: log-normal spread of dispersions), Section 4 (hierarchical model, conditional posterior Eq. (4.1), hyper-parameter estimation, Wald test and local FDR) and Section 5, <https://doi.org/10.1093/biostatistics/kxs033> (PMC3590927).
