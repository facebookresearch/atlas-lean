# Dominance And Interaction Models

The additive, dominance and pairwise-interaction logistic models at a locus
with `m > 0` alleles. The last allele is the reference, leaving `m - 1`
additive coefficients; all models share the intercept `θ` and covariate term `C`.
Dominance uses `1 - |1 - x|`, and interaction uses each distinct pair once.
The heterozygous and homozygous effects are per-allele contributions; a
heterozygote carrying two distinct alleles includes both contributions.

Additive is nested in dominance for all bounded dosages. Dominance is nested
in interaction on diploid hard calls (dosages in `{0, 1, 2}` summing to two),
with pair coefficient `d_j + d_h`. This genotype-domain restriction is explicit:
the displayed dosage bounds alone do not imply dominance-to-interaction nesting.

The comparison rule uses the upper tail of a chi-square reference law at
`-2 (ℓ₀ - ℓ₁)`. Its nominal coefficient-count differences are `m` and
`m (m - 1) / 2 - m`, with subtraction in `ℤ`. Calibration is defined only
for positive degrees of freedom. These are prescribed reference calibrations,
not an exact sampling-distribution assertion or a design-rank assertion.

## Sources

- T. L. Lenz et al., "Widespread non-additive and interaction effects within HLA loci modulate the risk of autoimmune diseases", Nature Genetics 47 (2015), 1085–1090, Online Methods, Eqs. (1)–(4). https://doi.org/10.1038/ng.3379
