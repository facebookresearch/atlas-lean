# Concentration of corrected Spearman correlation

This page asks how closely a rank-based (Spearman) correlation matrix of microbiome log abundances, computed from ranks of values corrected for sample-specific sampling fractions and taxon-specific sequencing efficiencies, estimates the rank-correlation matrix of the corrected values when the number of taxa is large.

**Model.** For samples $i = 1, \dots, n$ and taxa $j = 1, \dots, d$, let $A_{ij} \ge 0$ be the unobserved absolute abundance and $O_{ij}$ the observed count. Presence indicators $M_{ij} \in \{0,1\}$ are random with $M_i = (M_{i1}, \dots, M_{id})$ independent across samples. When $M_{ij} = 1$,

$$O_{ij} = S_i\, C_j\, A_{ij}\, E_{ij}, \qquad o_{ij} = s_i + c_j + a_{ij} + e_{ij}$$

(lower case denotes logarithms), where $s_i$ is a sample-specific sampling fraction, $c_j$ a taxon-specific sequencing efficiency, $\mathbb{E}(a_{ij}) = \alpha_j$, $\operatorname{Cov}(a_{il}, a_{im}) = \sigma^0_{lm}$, and $e_{ij}$ i.i.d. with mean $0$ and variance $\sigma_e^2$. Write $\Sigma^0 = [\sigma^0_{lm}]$ for the covariance matrix of the log absolute abundances.

**Bias removal.** Centering over samples eliminates $c_j$:

$$o_{ij} - \bar o_{\cdot j} = (s_i - \bar s_{\cdot}) + (a_{ij} - \bar a_{\cdot j}) + (e_{ij} - \bar e_{\cdot j}),$$

where a bar with a dot denotes the average over the samples. With $d(i) = \{ j : M_{ij} = 1 \}$, the sampling-fraction difference is estimated by a (variance-weighted) average over the taxa present in sample $i$,

$$\widehat{s_i - \bar s_{\cdot}} = \sum_{j \in d(i)} w_j\, (o_{ij} - \bar o_{\cdot j}), \qquad w_j \propto \frac{1}{\operatorname{Var}(o_{ij} - \bar o_{\cdot j})}, \ \ \sum_{j\in d(i)} w_j = 1,$$

and $\hat y_{ij} = (o_{ij} - \bar o_{\cdot j}) - \widehat{s_i - \bar s_{\cdot}}$ converges in probability to $y_{ij} = (a_{ij} - \bar a_{\cdot j}) + (e_{ij} - \bar e_{\cdot j})$ as $|d(i)| \to \infty$, provided the covariance matrix $\Sigma^0$ lies in the class $U(K) = \{\Sigma : \sigma_{jj} < K \text{ for all } j,\ d^{-2}\sum_{l \ne m} \sigma_{lm} = o(1)\}$ for some constant $K$ (Assumption 1).

**Ranks and the Spearman estimator.** For each taxon $j$, let $r_{ij}$ be the rank of $y_{ij}$ and $\hat r_{ij}$ the rank of $\hat y_{ij}$ among the samples, so that $r_{ij}, \hat r_{ij} \in \{1, 2, \dots, n\}$, and $\hat r_{ij}$ converges in probability to $r_{ij}$ as $|d(i)| \to \infty$. The target is $S = [s_{lm}]$ with $s_{lm} = \operatorname{Corr}(r_{il}, r_{im})$, the correlation matrix of the ranks $r_{ij}$. With $n(l) = \{i : M_{il} = 1\}$ and $n(l,m) = \{i : M_{il} = M_{im} = 1\}$, the estimator is $S_n = [\hat s_{lm}]$, $\hat s_{lm} = \hat\sigma^r_{lm}/\sqrt{\hat\sigma^r_{ll}\hat\sigma^r_{mm}}$, where $\hat\mu^r_l = |n(l)|^{-1}\sum_{i \in n(l)} \hat r_{il}$ and $\hat\sigma^r_{lm} = |n(l,m)|^{-1}\sum_{i \in n(l,m)} (\hat r_{il} - \hat\mu^r_l)(\hat r_{im} - \hat\mu^r_m)$; this is the Pearson-type estimator of the corrected values with the $\hat y_{ij}$ replaced by the $\hat r_{ij}$.

**Presence probabilities.** For every taxon $l$ let $\delta_l = \frac1n \sum_{i=1}^n P(M_{il} = 1)$, and for every pair $l \ne m$ let $\delta_{l,m} = \frac1n \sum_{i=1}^n P(M_{il} = 1, M_{im} = 1)$. The symbol $\delta_{\min}$ denotes a fixed positive constant that is a common lower bound for all of them: Assumption 3 requires $\delta_l > \delta_{\min}$ for every taxon $l$ and $\delta_{l,m} > \delta_{\min}$ for every pair $l \ne m$.

**Notation for the rate.** For a $d \times d$ matrix $B = [b_{lm}]$, $\|B\|_{\max} = \max_{l,m} |b_{lm}|$ is its largest entry in absolute value. For random quantities $X_n$ and positive numbers $r_n$, $X_n = O_p(r_n)$ means that $X_n / r_n$ is bounded in probability.

**Theorem.** Let $\Sigma^0 \in U(K)$ and let Assumption 3 hold with some $\delta_{\min} > 0$. The same rate holds for the Spearman version, the same estimator with the $\hat y_{ij}$ replaced by their ranks:

$$\| S_n - S \|_{\max} = O_p\!\left(\sqrt{\frac{\log d}{n}}\right).$$

## Expansion

The additive log-scale model turns the two unknown biases into row and column effects. Column effects vanish on centering, and a per-sample average of centered values isolates the row effect. The $\sqrt{\log d / n}$ rate for the ranks follows from Hoeffding-type tail bounds, which apply because standardized ranks are bounded, applied entrywise and a union bound over the $d^2$ pairs.

## Sources

- H. Lin, M. Eggesbø and S. D. Peddada, "Linear and nonlinear correlation estimators unveil undescribed taxa interactions in microbiome data", Nature Communications 13 (2022), 4946, Methods, Theorem 2, <https://doi.org/10.1038/s41467-022-32243-x>, PMCID: PMC9399263.
