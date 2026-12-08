# Concentration of corrected Pearson correlation

This page asks how closely a Pearson-type correlation matrix of microbiome log abundances, computed after removing the sample-specific sampling fractions and the taxon-specific sequencing efficiencies, estimates the correlation matrix of the bias-corrected values when the number of taxa is large.

**Model.** For samples $i = 1, \dots, n$ and taxa $j = 1, \dots, d$, let $A_{ij} \ge 0$ be the unobserved absolute abundance and $O_{ij}$ the observed count. Presence indicators $M_{ij} \in \{0,1\}$ are random with $M_i = (M_{i1}, \dots, M_{id})$ independent across samples. When $M_{ij} = 1$,

$$O_{ij} = S_i\, C_j\, A_{ij}\, E_{ij}, \qquad o_{ij} = s_i + c_j + a_{ij} + e_{ij}$$

(lower case denotes logarithms), where $s_i$ is a sample-specific sampling fraction, $c_j$ a taxon-specific sequencing efficiency, $\mathbb{E}(a_{ij}) = \alpha_j$, $\operatorname{Cov}(a_{il}, a_{im}) = \sigma^0_{lm}$, and $e_{ij}$ i.i.d. with mean $0$ and variance $\sigma_e^2$. Write $\Sigma^0 = [\sigma^0_{lm}]$ for the covariance matrix of the log absolute abundances. The target is their correlation matrix $R^0 = [\rho^0_{lm}]$, with $\rho^0_{lm} = \sigma^0_{lm}/\sqrt{\sigma^0_{ll}\sigma^0_{mm}}$.

**Bias removal.** Centering over samples eliminates $c_j$:

$$o_{ij} - \bar o_{\cdot j} = (s_i - \bar s_{\cdot}) + (a_{ij} - \bar a_{\cdot j}) + (e_{ij} - \bar e_{\cdot j}),$$

where a bar with a dot denotes the average over the samples. With $d(i) = \{ j : M_{ij} = 1 \}$, the sampling-fraction difference is estimated by a (variance-weighted) average over the taxa present in sample $i$,

$$\widehat{s_i - \bar s_{\cdot}} = \sum_{j \in d(i)} w_j\, (o_{ij} - \bar o_{\cdot j}), \qquad w_j \propto \frac{1}{\operatorname{Var}(o_{ij} - \bar o_{\cdot j})}, \ \ \sum_{j\in d(i)} w_j = 1,$$

and $\hat y_{ij} = (o_{ij} - \bar o_{\cdot j}) - \widehat{s_i - \bar s_{\cdot}}$ converges in probability to $y_{ij} = (a_{ij} - \bar a_{\cdot j}) + (e_{ij} - \bar e_{\cdot j})$ as $|d(i)| \to \infty$, provided the covariance matrix $\Sigma^0$ lies in the class $U(K) = \{\Sigma : \sigma_{jj} < K \text{ for all } j,\ d^{-2}\sum_{l \ne m} \sigma_{lm} = o(1)\}$ for some constant $K$ (Assumption 1).

**Correlation of the corrected values.** The covariance of the $y$'s has $\sigma_{lm} = (1 - \tfrac1n)\sigma^0_{lm}$ off the diagonal and $\sigma_{ll} = (1 - \tfrac1n)(\sigma^0_{ll} + \sigma_e^2)$ on it, so

$$\rho_{lm} = \frac{\sigma^0_{lm}}{\sqrt{(\sigma^0_{ll} + \sigma_e^2)(\sigma^0_{mm} + \sigma_e^2)}} \ \approx \ \rho^0_{lm} \qquad \text{when } \sigma_e^2 \ll \sigma^0_{ll}.$$

**Estimator.** Let $R = [\rho_{lm}]$ (unit diagonal) and let $R_n = [\hat\sigma_{lm}/\sqrt{\hat\sigma_{ll}\hat\sigma_{mm}}]$, where, with $n(l) = \{i : M_{il} = 1\}$ and $n(l,m) = \{i : M_{il} = M_{im} = 1\}$, $\hat\mu_l = |n(l)|^{-1}\sum_{i \in n(l)} \hat y_{il}$ is the mean over all samples containing taxon $l$ and $\hat\sigma_{lm} = |n(l,m)|^{-1}\sum_{i \in n(l,m)} (\hat y_{il} - \hat\mu_l)(\hat y_{im} - \hat\mu_m)$, so that $\hat\sigma_{ll}$ averages over $n(l)$. This differs from the usual pairwise-complete Pearson correlation, whose means and variances are taken over $n(l,m)$.

**Presence probabilities.** For every taxon $l$ let $\delta_l = \frac1n \sum_{i=1}^n P(M_{il} = 1)$, and for every pair $l \ne m$ let $\delta_{l,m} = \frac1n \sum_{i=1}^n P(M_{il} = 1, M_{im} = 1)$; these are the presence probabilities averaged over samples. The symbol $\delta_{\min}$ denotes a fixed positive constant that is a common lower bound for all of them: $\delta_l > \delta_{\min}$ for every taxon $l$ and $\delta_{l,m} > \delta_{\min}$ for every pair $l \ne m$ (Assumption 3, minimal probability of presence).

**Notation for the rate.** For a $d \times d$ matrix $B = [b_{lm}]$, $\|B\|_{\max} = \max_{l,m} |b_{lm}|$ is its largest entry in absolute value. For random quantities $X_n$ and positive numbers $r_n$, $X_n = O_p(r_n)$ means that $X_n / r_n$ is bounded in probability.

**Theorem.** If $\Sigma^0 \in U(K)$ and the presence probabilities averaged over samples are bounded below by some $\delta_{\min} > 0$, that is $\delta_l = \frac1n \sum_{i=1}^n P(M_{il} = 1) > \delta_{\min}$ for every taxon $l$ and $\delta_{l,m} = \frac1n \sum_{i=1}^n P(M_{il} = 1, M_{im} = 1) > \delta_{\min}$ for every pair $l \ne m$ (Assumption 3), then

$$\| R_n - R \|_{\max} = O_p\!\left(\sqrt{\frac{\log d}{n}}\right).$$

## Expansion

The additive log-scale model turns the two unknown biases into row and column effects. Column effects vanish on centering. The row effect is common to every present taxon of sample $i$, while the signal terms $a_{ij} - \bar a_{\cdot j}$ average to approximately zero over many taxa when correlations are sparse, so a per-sample average of centered values isolates the bias. Once both effects are removed, correlations among the corrected values differ from those of the absolute abundances only through the measurement-noise inflation of the variances. The $\sqrt{\log d / n}$ rate follows from sub-Gaussian tail bounds applied entrywise and a union bound over the $d^2$ pairs.

## Sources

- H. Lin, M. Eggesbø and S. D. Peddada, "Linear and nonlinear correlation estimators unveil undescribed taxa interactions in microbiome data", Nature Communications 13 (2022), 4946, Methods, Theorem 1, <https://doi.org/10.1038/s41467-022-32243-x>, PMCID: PMC9399263.
