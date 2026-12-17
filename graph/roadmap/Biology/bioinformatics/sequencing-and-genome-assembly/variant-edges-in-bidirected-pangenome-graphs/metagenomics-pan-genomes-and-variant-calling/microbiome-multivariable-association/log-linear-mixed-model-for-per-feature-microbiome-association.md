# Log-linear mixed model for per-feature microbiome association

Let $c_{fs} \ge 0$ be the abundance (count or relative count) of microbial feature $f \in \{0, \dots, p-1\}$ in sample $s \in \{0, \dots, n-1\}$, with every sample total $\sum_g c_{gs}$ positive and every feature positive in some sample. There are $j$ subjects $t \in \{0, \dots, j-1\}$, and sample $s$ comes from subject $\mathrm{subject}(s)$; a subject may have no samples. The data have repeated measures when two samples share a subject. Let $x_s \in \mathbb{R}^q$ be the fixed-effect metadata of sample $s$, $z_s \in \mathbb{R}^r$ its random-effect design, and $X$ the design matrix whose row $s$ is $(1, x_s)$ (the first coordinate is the intercept).

**Preprocessing.** The relative abundances are $a_{fs} = c_{fs} / \sum_g c_{gs}$, the pseudocount $\delta_f$ is half the smallest positive value among $a_{f0}, \dots, a_{f,n-1}$, and the log abundances are $y_{fs} = \log(a_{fs} + \delta_f)$.

**Model.** On a probability space, for each feature $f$ let $\beta_f = (\beta_{f0}, \beta_{f1}, \dots, \beta_{fq})$ be real coefficients, $\sigma_f^2 \ge 0$, and, when there are repeated measures, $G_f$ a positive semidefinite $r \times r$ matrix. The responses are

$$Y_{fs} = \beta_{f0} + \sum_k x_{sk}\, \beta_{fk} + z_s^{\top} b_{f,\mathrm{subject}(s)} + \varepsilon_{fs},$$

where $\varepsilon_f \sim \mathcal N(0, \sigma_f^2\, \mathrm{Id}_n)$, and with repeated measures the subject effects $b_{f,t} \in \mathbb{R}^r$ of all $j$ subjects $t$ satisfy $b_{f,t} \sim \mathcal N(0, G_f)$, are mutually independent, and the family $(b_{f,t})_t$ is independent of $\varepsilon_f$, while without repeated measures the term $z_s^{\top} b_{f,\mathrm{subject}(s)}$ is absent. The observed log abundances are one outcome $\omega_0$ of the model: $Y_{fs}(\omega_0) = y_{fs}$.

**Fitting.** For variance components $\theta = (G, \sigma^2)$, the response covariance is $V_\theta$ with $(V_\theta)_{st} = [\text{repeated measures}]\,[\mathrm{subject}(s) = \mathrm{subject}(t)]\, z_s^{\top} G z_t + [s = t]\, \sigma^2$, where $[\cdot]$ is $1$ for a true condition and $0$ otherwise. For a response $y$, the GLS estimate is $\hat\beta = (X^{\top} V_\theta^{-1} X)^{-1} X^{\top} V_\theta^{-1} y$ with covariance $(X^{\top} V_\theta^{-1} X)^{-1}$, and the restricted deviance is $\log\det V_\theta + \log\det(X^{\top} V_\theta^{-1} X) + e^{\top} V_\theta^{-1} e$ with $e = y - X\hat\beta$. A REML fit is an admissible $\theta$ ($G$ positive semidefinite, $\sigma^2 > 0$, $V_\theta$ and $X^{\top} V_\theta^{-1} X$ positive definite) minimizing the restricted deviance over all admissible components. A rule $\mathrm{fit}$ assigns components to each feature and response; assume that $\mathrm{fit}$ gives a REML fit at every observed $y_f$ and, almost surely, at every $Y_f$. For each pair $(f, k)$ with $k \in \{1, \dots, q\}$ let $R_{fk}$ be a probability law on $\mathbb{R}$ that, whenever $\beta_{fk} = 0$, is the law of the studentized statistic $T_{fk}$, the GLS estimate of $\beta_{fk}$ computed from $Y_f$ with its fitted components divided by the square root of its fitted variance. Let $\mathrm{level} \in [0, 1]$.

**Statement.** Then there are $a$, $\delta$, $y$, estimates $\hat\beta$, standard errors $\mathrm{se}$, nominal and adjusted $p$-values and a reported set of pairs such that:

1. $a_{fs} = c_{fs} / \sum_g c_{gs}$;
2. $\delta_f > 0$, $a_{fs} = 2\delta_f$ for some $s$, and $2\delta_f \le a_{fs}$ whenever $a_{fs} > 0$;
3. $y_{fs} = \log(a_{fs} + \delta_f) = Y_{fs}(\omega_0)$;
4. each $Y_f$ is Gaussian with mean $X\beta_f$ and covariance $V_{(G_f, \sigma_f^2)}$;
5. $\mathrm{fit}$ gives a REML fit at $y_f$, and $\hat\beta_f$ is the GLS estimate under those components;
6. without repeated measures, $\hat\beta_f$ minimizes $\sum_s (y_{fs} - (Xv)_s)^2$ over all $v$;
7. $\mathrm{se}_{fk} > 0$ is the square root of the fitted variance of $\hat\beta_{fk}$;
8. the nominal $p$-value $R_{fk}\{t : |\hat\beta_{fk} / \mathrm{se}_{fk}| \le |t|\}$ lies in $[0, 1]$, and if $\beta_{fk} = 0$, the random $p$-value $R_{fk}\{t : |T_{fk}| \le |t|\}$ is valid: it is at most $u$ with probability at most $u$, for every $u \in [0, 1]$;
9. the adjusted $p$-values lie in $[0, 1]$, and for every $\alpha \in [0, 1]$, the pair $(f, k)$ is rejected by the [Benjamini–Hochberg procedure](../../../../../../Probability/hypothesis-testing/benjamini-hochberg-procedure/bh-rejections.md) at level $\alpha$, applied to all $pq$ nominal $p$-values together, if and only if its adjusted $p$-value is at most $\alpha$;
10. the reported pairs are those whose adjusted $p$-value is below $\mathrm{level}$.

## Remarks

The source's claims beyond the statement above. Microbiome profiles are compositional, sparse and far from normal, which tempts count models
(negative binomial, zero-inflated, compound Poisson). In the source's simulations with realistic
synthetic communities, those models often inflated the false discovery rate, while the log-linear
model on normalized data kept it near target and stayed well powered, especially with several
correlated covariates. The random subject effect absorbs the within-subject correlation of
longitudinal samples. Without it, repeated samples from the same person count as independent, which
makes the inference anti-conservative. Low-information features, such as those with more than 90%
zeros or very low variance, are usually filtered out before fitting.

## Sources

- H. Mallick, A. Rahnavard, L. J. McIver, et al., "Multivariable association
  discovery in population-scale meta-omics studies", PLoS Computational Biology 17 (2021) e1009442,
  "Design and implementation", the repeated-measures simulations and the HMP2 analysis (Fig 5),
  <https://doi.org/10.1371/journal.pcbi.1009442> (PMC8714082).
