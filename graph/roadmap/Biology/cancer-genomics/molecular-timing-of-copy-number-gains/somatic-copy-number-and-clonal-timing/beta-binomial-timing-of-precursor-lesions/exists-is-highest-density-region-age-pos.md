# Highest-density intervals for the ancestor's birth age

For positive prior shapes `a, b`,
counts `nj ≤ nk`, `tk > 0` and at least one posterior shape at least one
(`1 ≤ a + nj ∨ 1 ≤ b + nk - nj`), every mass `γ ∈ (0, 1)` has a
highest-density interval `[L, U] ⊆ [0, tk]` for the posterior law of the birth age, whose density
is `x ↦ betaPDFReal (a + nj) (b + nk - nj) (x / tk) / tk`, and one for the posterior law of the
elapsed time `tk - tj`, whose density is `x ↦ betaPDFReal (a + nj) (b + nk - nj) (1 - x / tk) / tk`.

## Sources

- S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”, https://doi.org/10.1038/s41467-017-00962-1, construct 90% highest-posterior-density intervals for the prior `Beta(34, 1.6)` and report 90% credible intervals for `tk - tj` under three other priors; S. Jones et al., “Comparative lesion sequencing provides insights into tumor evolution”, PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do not prove that highest-density intervals exist, nor treat masses other than 90%.
