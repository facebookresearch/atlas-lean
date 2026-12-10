# Conservative estimate of the false-null fraction

This page concerns a less conservative variant of the conjunction test for shared genetic association. That variant needs an estimate, for each trait, of the fraction of tested SNPs whose null hypothesis is false. The page asks how the expected value of the estimator built from Storey's estimator compares with the true fraction.

For trait $i$, let $p_i^{(1)}, \dots, p_i^{(n)}$ be the p-values of $n$ tests, one per SNP. Let $\pi_i$ be the true fraction of non-null tests among them, that is, of tests whose null hypothesis is false. Let $\lambda \in [0,1)$ be a tuning parameter. A less conservative variant uses the estimated fraction of false nulls among $n$ tests of trait $i$, from Storey's estimator at tuning parameter $\lambda \in [0,1)$:

$$\hat\pi_i(\lambda) = 1 - \frac{\#\{j : p_i^{(j)} > \lambda\}}{(1 - \lambda)\, n}.$$

Here $\#\{j : p_i^{(j)} > \lambda\}$ is the number of the $n$ tests whose p-value exceeds $\lambda$, and $E$ denotes expectation.

**Lemma.** If null p-values are uniform, $E[\hat\pi_i(\lambda)] \le \pi_i$, the true fraction of non-null tests, so the estimate is conservative.

## Depends on

- [Storey's estimator of the null proportion](../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/storey-pi0.md)

## Proof depends on

- [Conservative bias of Storey's null proportion estimator](../../../../../Probability/hypothesis-testing/two-groups-model-and-local-false-discovery-rates/le-integral-storey-pi0.md)

## Expansion

For Storey's estimator, $E[\#\{p > \lambda\}] = (1-\pi_i)n(1-\lambda) + \sum_{\text{non-null } j} P(p^{(j)} > \lambda) \ge (1 - \pi_i)n(1-\lambda)$, giving $E[\hat\pi_i(\lambda)] \le \pi_i$. Storey posed $\#\{p > \lambda\}/((1-\lambda)n)$ as an estimate of the proportion of true nulls. Franke et al. point out that an earlier relaxed conjunction method inverted this expression incorrectly, and they give the corrected form above, used with $\lambda = 0.25$.

## Sources

- B. Franke, J. L. Stein, S. Ripke, V. Anttila, D. P. Hibar, K. J. E. van Hulzen, A. Arias-Vasquez, J. W. Smoller, T. E. Nichols, M. C. Neale et al., "Genetic influences on schizophrenia and subcortical brain volumes: large-scale proof of concept", Nature Neuroscience 19 (2016), Online Methods ("Conjunction analysis"), <https://doi.org/10.1038/nn.4228>, PMCID: PMC4852730.
- J. D. Storey, "A direct approach to false discovery rates", Journal of the Royal Statistical Society Series B 64 (2002), 479–498, <https://doi.org/10.1111/1467-9868.00346>.
