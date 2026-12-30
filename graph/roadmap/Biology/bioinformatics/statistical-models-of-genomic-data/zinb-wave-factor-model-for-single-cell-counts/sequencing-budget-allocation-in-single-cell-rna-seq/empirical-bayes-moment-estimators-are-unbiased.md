# Empirical Bayes moment estimators are unbiased

In the [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md), take any law $P_X$ on the simplex, any number of cells $n_{\mathrm{cells}} \ge 1$, any depth $n_{\mathrm{reads}} > 0$ and any known size factors $\gamma_c > 0$. For every gene $g$ and every integer $k \ge 1$, the [empirical Bayes moment estimator](empirical-bayes-moment-estimators-for-single-cell-counts.md) $\hat M^{\mathrm{EB}}_{k,g}$ is integrable and

$$\mathbb{E}\big[\hat M^{\mathrm{EB}}_{k,g}\big] = M_{k,g} = \mathbb{E}[X_{cg}^k],$$

and for every two genes $g_1 \ne g_2$ the estimator $\hat M^{\mathrm{EB}}_{11,g_1g_2}$ is integrable and

$$\mathbb{E}\big[\hat M^{\mathrm{EB}}_{11,g_1g_2}\big] = M_{11,g_1g_2} = \mathbb{E}[X_{cg_1} X_{cg_2}].$$

## Depends on

- [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md)
- [Empirical Bayes moment estimators for single-cell counts](empirical-bayes-moment-estimators-for-single-cell-counts.md)

## Proof depends on

- [Factorial moments of the Poisson law](../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/factorial-moments-of-the-poisson-law.md)

## Sources

- M. J. Zhang, V. Ntranos, D. Tse, "Determining sequencing depth in a single-cell RNA-seq experiment", Nature Communications 11 (2020) 774, Supplementary Information, Supplementary Note 5, Section 5.1, Eqs. (43), (44) and (46), p. 34, and Supplementary Note 7, Section 7.2 (the bias computations in the proof of Lemma 1), p. 42, <https://doi.org/10.1038/s41467-020-14482-y>.
