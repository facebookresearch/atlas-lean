# Mean squared error of the empirical Bayes first and second moment estimators

In the [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md), take any law $P_X$ on the simplex, any number of cells $n_{\mathrm{cells}} \ge 1$, any depth $n_{\mathrm{reads}} > 0$ and any known size factors $\gamma_c > 0$, and let $B = n_{\mathrm{cells}} n_{\mathrm{reads}}$. Write

$$\eta_1 = \frac{1}{n_{\mathrm{cells}}} \sum_{c=1}^{n_{\mathrm{cells}}} \frac{1}{\gamma_c}, \qquad \eta_2 = \frac{1}{n_{\mathrm{cells}}} \sum_{c=1}^{n_{\mathrm{cells}}} \frac{1}{\gamma_c^2}.$$

For every gene $g$, the [empirical Bayes moment estimators](empirical-bayes-moment-estimators-for-single-cell-counts.md) of the first two moments have mean squared errors

$$\mathbb{E}\big[(\hat M^{\mathrm{EB}}_{1,g} - M_{1,g})^2\big] = \frac{\mathrm{Var}[X_{cg}]}{n_{\mathrm{cells}}} + \frac{\eta_1 M_{1,g}}{B},$$

$$\mathbb{E}\big[(\hat M^{\mathrm{EB}}_{2,g} - M_{2,g})^2\big] = \frac{\mathrm{Var}[X_{cg}^2]}{n_{\mathrm{cells}}} + \frac{4 \eta_1 M_{3,g}}{B} + \frac{2 \eta_2 M_{2,g}}{B\, n_{\mathrm{reads}}}.$$

**Depth at a fixed budget.** Fix $B > 0$ and the numbers $\eta_1, \eta_2$ (as when all size factors are equal), and let $n_{\mathrm{cells}} = B / n_{\mathrm{reads}}$ range over the positive reals as $n_{\mathrm{reads}}$ ranges over $(0, \infty)$. Then the first error equals $(n_{\mathrm{reads}} \mathrm{Var}[X_{cg}] + \eta_1 M_{1,g})/B$, which is nondecreasing in $n_{\mathrm{reads}}$ and has infimum $\eta_1 M_{1,g}/B$ as $n_{\mathrm{reads}} \to 0$. If $\mathrm{Var}[X_{cg}^2] > 0$, that is if $X_{cg}$ is not almost surely constant, the second error has the unique minimizer

$$n^*_{\mathrm{reads}} = \sqrt{\frac{2 \eta_2 M_{2,g}}{\mathrm{Var}[X_{cg}^2]}}, \qquad n^*_{\mathrm{cells}} = B \sqrt{\frac{\mathrm{Var}[X_{cg}^2]}{2 \eta_2 M_{2,g}}},$$

and the minimizing depth $n^*_{\mathrm{reads}}$ does not depend on $B$.

## Remarks

The source's claims beyond the statement above. With all size factors close to $1$ and a typical gene of relative expression of order $1/G$, the source estimates $n^*_{\mathrm{reads}} \approx \sqrt{2}\, G$ for the second moment, so the optimal mean number of reads of that gene per cell is of order one (Supplementary Note 5, Eq. (60), p. 36). For gamma distributed $X_{cg}$ it gives analogous error expressions and optimal depths for the method-of-moments estimators of the gamma shape and scale, derived from an asymptotic normal approximation (Lemma 2, Eqs. (56), (57) and (59), p. 35, and Supplementary Note 7, Section 7.3, Eqs. (92) to (104), p. 44).

## Depends on

- [Poisson sampling model of single-cell counts](poisson-sampling-model-of-single-cell-counts.md)
- [Empirical Bayes moment estimators for single-cell counts](empirical-bayes-moment-estimators-for-single-cell-counts.md)

## Proof depends on

- [Empirical Bayes moment estimators are unbiased](empirical-bayes-moment-estimators-are-unbiased.md)
- [Factorial moments of the Poisson law](../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/factorial-moments-of-the-poisson-law.md)
- [Variance of the Poisson distribution](../../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/moments-kernels-and-identifiability-of-the-poiss/variance-nat-cast-poisson-measure.md)

## Sources

- M. J. Zhang, V. Ntranos, D. Tse, "Determining sequencing depth in a single-cell RNA-seq experiment", Nature Communications 11 (2020) 774, Supplementary Information, Supplementary Note 5, Section 5.1, Lemma 2, Eqs. (54), (55) and (58), p. 35, and its proof, Supplementary Note 7, Section 7.3, Eqs. (87) to (91), p. 43 (the source writes $c_{g,1}, c_{g,2}$ for $\eta_1, \eta_2$ and states the minimizer without the hypothesis $\mathrm{Var}[X_{cg}^2] > 0$, which this page adds; treating $n_{\mathrm{cells}}$ as a positive real and $\eta_1, \eta_2$ as fixed in the optimization is this page's reading of the source's), <https://doi.org/10.1038/s41467-020-14482-y>.
