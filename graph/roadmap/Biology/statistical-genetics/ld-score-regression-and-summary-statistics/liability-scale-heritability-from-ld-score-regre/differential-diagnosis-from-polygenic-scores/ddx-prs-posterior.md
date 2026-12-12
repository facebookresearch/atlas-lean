# DDx-PRS configuration and diagnostic posteriors

The `2^n` liability-threshold regions
partition the population. Random sampling within each diagnostic category allocates its clinical
prior to these regions. A joint Gaussian model supplies their truncated score likelihoods;
Bayes weights give the configuration posterior and their diagnostic sums are probabilities.

The case-control score transformation and the analytical liability and liability-score covariance
prescriptions are supplied model inputs. Their arguments are prevalences, case fractions,
liability-scale SNP heritabilities, genetic correlations, and reference-panel score covariances.
The population identity `corrSq_liability_eq` does not derive the case-control transformation.
The cross-trait models identify genetic cross-moments, with potentially overlapping training
samples; they are not assumed to establish standardized association scores. The full empirical
reference covariance includes shared-control inflation.

Positive definite joint covariance, positive truncation/category masses, and positive finite
evidence ensure all normalizations are valid. The posterior kernel is identified almost
everywhere under the evidence law, as in
`Cslib.MachineLearning.Bayesian.posterior_ae_eq_of_mul_eq`; the displayed Bayes weights are
pointwise on the stated evidence domain. Normalization is a conclusion, not a hypothesis.
All densities below are explicit Gaussian integrals of these inputs. No labeled tuning sample
is an argument of the construction.

## Sources

- W. J. Peyrot, G. Panagiotaropoulou, L. M. Olde Loohuis et al., "Distinguishing different psychiatric disorders using DDx-PRS", Nature Genetics (2026), https://doi.org/10.1038/s41588-026-02684-x, Results, "Overview of methods", Equation (1), and Methods, "DDx-PRS method", steps 1–4 and Equation (2).
