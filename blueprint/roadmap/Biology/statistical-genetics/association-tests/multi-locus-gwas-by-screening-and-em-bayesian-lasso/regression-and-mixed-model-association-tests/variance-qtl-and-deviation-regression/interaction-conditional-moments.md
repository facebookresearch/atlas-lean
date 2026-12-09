# Interaction conditional moments

For `Y = μ + γ X₁ X₂ + ε` under a probability measure, with `X₁` measurable, the conditional
mean in genotype group `x` is `μ + γ m x` and its conditional variance is `γ² v₂ x² + v`, where
`m` and `v₂` are the mean and variance of `X₂` and `v` is the variance of `ε`.
The partner and noise are square-integrable and measurable, the noise is centered,
and the partner-noise pair is independent of genotype, with partner and noise independent.
Conditioning is restricted to positive-probability genotype groups.

A nonzero interaction and positive partner variance produce a variance QTL when two
supported genotype counts have different squares. When `m = 0`, every supported group
has mean `μ`, so the variance effect persists without a marginal mean effect.
The variance-QTL criterion can nominate a locus without specifying the partner; this is
the rationale for screening before targeted interaction tests rather than an exhaustive
partner search. This statement does not assert a multiple-testing or power guarantee.

DRM is defined by `IsDRMFit` and `drmNull`; Brown–Forsythe applies genotype ANOVA to the
same median-centered deviations, while Levene centers at `groupPhenotypeMean`.
The reported simulation robustness and BMI/FTO findings are empirical context.

## Sources

- A. R. Marderstein, E. R. Davenport, S. Kulm et al., "Leveraging phenotypic variability to identify genetic interactions in human phenotypes", American Journal of Human Genetics (2021), Material and Methods ("Description and implementation of variance tests") and Results, Figures 1–2, https://doi.org/10.1016/j.ajhg.2020.11.016.
