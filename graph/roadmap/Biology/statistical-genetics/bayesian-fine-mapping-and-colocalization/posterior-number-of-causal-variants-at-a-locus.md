# Posterior number of causal variants at a locus

Let a locus have $m \ge 0$ variants, with marginal association $z$-scores $S = (S_1, \dots, S_m)^\top \in \mathbb R^m$ and LD matrix $\Sigma$, assumed positive definite with unit diagonal. Let $\sigma \in \mathbb R$, and let $\gamma_1, \dots, \gamma_m \in [0, 1]$ be the variants' causal probabilities (a constant $\gamma_i = \gamma$ is the common-probability prior).

**Observation model.** For normalized causal effects $\Lambda = (\lambda_1, \dots, \lambda_m)^\top$, the [observation law](observation-law.md) is $S \mid \Lambda \sim N(\Sigma\Lambda, \Sigma)$. Under it, for every $\Lambda$ and every variant $c$, $S_c \sim N\big((\Sigma\Lambda)_c, 1\big)$, and $(\Sigma\Lambda)_c = \lambda_c$ exactly when $\sum_{j \ne c} \Sigma_{cj}\lambda_j = 0$.

**Configurations.** A causal configuration is $C \in \{0,1\}^m$, with $c_i = 1$ when variant $i$ is causal, and its [number of causal variants](causal-count.md) is $|C| = \#\{i : c_i = 1\}$. For every $C$:

- the [effect covariance](effect-covariance.md) $\Sigma_C = \operatorname{diag}(\sigma^2 c_1, \dots, \sigma^2 c_m)$ is positive semidefinite, and under the prior $\Lambda \mid C \sim N(0, \Sigma_C)$ the effect $\lambda_i$ of each non-causal variant is $0$ almost surely;
- the [association covariance](association-covariance.md) $\Sigma + \Sigma\Sigma_C\Sigma$ is positive definite;
- the [configuration law](configuration-law.md), the law of $\Sigma\Lambda + \varepsilon$ for independent $\Lambda \sim N(0, \Sigma_C)$ and $\varepsilon \sim N(0, \Sigma)$, is $S \mid C \sim N(0,\ \Sigma + \Sigma\Sigma_C\Sigma)$, and it has the [configuration likelihood](configuration-likelihood.md) $P(S \mid C)$, the [Gaussian density](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-pdfreal.md) of that law, as its density with respect to Lebesgue measure.

**Posterior number of causal variants.** The [configuration prior](configuration-prior.md) $P(C) = \prod_{i : c_i = 1} \gamma_i \prod_{i : c_i = 0} (1-\gamma_i)$ is nonnegative and sums to $1$ over all $2^m$ configurations. The [joint law](joint-law.md) of $(C, S)$, which draws $C$ from $P$ and then $S$ from the configuration law, is a probability measure, and the [evidence](evidence.md) $\sum_C P(S \mid C)\,P(C)$, summed over all configurations including the empty one, is positive for every $S$. Let $N_c = |C|$, and take the [configuration posterior](configuration-posterior.md) to be the conditional distribution of $C$ given $S$ under the joint law; it is determined only up to a Lebesgue-null set of $S$. For Lebesgue-almost every $S$, the [posterior probability of exactly $k$ causal variants](count-posterior.md) satisfies, for every $k \in \mathbb N$,

$$\Pr(N_c = k \mid S) = \frac{\sum_{|C| = k} P(S \mid C)\, P(C)}{\sum_{C} P(S \mid C)\, P(C)},$$

it lies in $[0, 1]$, these probabilities sum to $1$ over $k = 0, \dots, m$, and they vanish for $k > m$. Also, for each such $S$, the posterior probability of **allelic heterogeneity**, $\Pr(N_c \ge 2 \mid S)$, is $\sum_{|C| \ge 2} P(S \mid C)\,P(C)$ divided by the evidence.

**Low-rank form of the likelihood.** Let $C$ be a configuration with $k = |C|$, and let $\alpha_1, \dots, \alpha_k$ list its causal indices, each exactly once ($k = 0$ included). Let [$U \in \mathbb R^{m \times k}$](causal-u.md) have $U_{\alpha_i, i} = \sigma$ and zeros elsewhere, and let [$V \in \mathbb R^{k \times m}$](causal-v.md) have $V_{i, j} = \sigma\,\Sigma_{\alpha_i, j}$. Write $A = \Sigma + \Sigma\Sigma_C\Sigma$. Then $\Sigma_C\Sigma = UV$, $A = \Sigma(I_m + UV)$ and

$$A^{-1} = (I_m + UV)^{-1}\Sigma^{-1}, \qquad (I_m + UV)^{-1} = I_m - U (I_k + V U)^{-1} V, \qquad \det A = \det\Sigma \cdot \det(I_k + VU),$$

so that $S^\top A^{-1} S = S^\top (I_m + UV)^{-1}\Sigma^{-1} S$ for every $S$.

## Remarks

The source's claims beyond the statement above.

Conditional on $\Lambda$, $S$ is Gaussian with mean $\Sigma\Lambda$ (each marginal statistic sums the causal effects through LD) and covariance $\Sigma$; a Gaussian prior on $\Lambda$ makes the marginal law Gaussian with covariance $\Sigma + \Sigma\Sigma_C\Sigma$. The posterior on $N_c$ is Bayes' rule summed over configurations of each size; in practice the sum is restricted to configurations with at most a few causal variants. Writing $\Sigma + \Sigma\Sigma_C\Sigma = \Sigma(I_m + \Sigma_C\Sigma)$ gives both the quadratic-form identity and the determinant factorization. Applied to GWAS summary statistics, the method was assessed in simulations and found that many genome-wide significant loci for complex traits are likely to carry two or more causal variants.

## Sources

- F. Hormozdiari, A. Zhu, G. Kichaev et al., "Widespread allelic heterogeneity in complex traits", The American Journal of Human Genetics 100 (2017), 789–802, Subjects and Methods ("Computing the Likelihood of Causal Configuration", "Computing the Number of Independent Causal Variants in a Locus", "Reducing the Computational Complexity for Computing the Likelihood of a Causal Status"; Equations 4–18, with Equation 2 the single-causal-variant case), <https://doi.org/10.1016/j.ajhg.2017.04.005> (PMC5420356). The source sets the causal diagonal entries of $\Sigma_C$ to $\sigma$ and $V_{i,j} = r_{\alpha_i, j}$; here they are $\sigma^2$ and $\sigma\,\Sigma_{\alpha_i, j}$, which gives the same $UV$ with $\sigma^2$ in place of the source's $\sigma$. Equation 9 prints the two inverse factors in the reverse order; the statement above uses $A^{-1} = (I_m + UV)^{-1}\Sigma^{-1}$.
