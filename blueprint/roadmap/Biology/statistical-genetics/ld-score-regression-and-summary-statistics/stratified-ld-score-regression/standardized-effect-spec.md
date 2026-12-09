# Properties of the standardized annotation effect size

If the per-SNP effect variances are
linear in the annotations, `σ²_j = ∑_c τ_c a_{jc}` for every SNP `j`, then
`τ*_c = M_h² sd_c τ_c / h_g²`, where the SNP count, total heritability and population standard
deviation all use the same SNP set `S`. This is the one-standard-deviation change in the linear
per-SNP heritability, holding other annotations fixed, divided by mean per-SNP heritability. It is
invariant under positive annotation rescaling with inverse coefficient rescaling, annotation shifts
with a compensating all-ones base coefficient, and nonzero trait rescaling. For every SNP set `C`,
`∑_{j ∈ C} σ²_j = ∑_{j ∈ C} ∑_c a_{jc} τ_c`.

Under a probability measure with mean-zero effects, `Var(β_j) = ∑_c a_{jc} τ_c` for every SNP `j`.
Nonzero total heritability makes the normalization meaningful and implies `S` is nonempty. A
constant annotation is allowed. The shift clause uses a base annotation distinct from the annotation
being shifted. For a standardized genotype matrix with `N ≠ 0` and residual variance
`σ²_e = N b + 1`, `𝔼[χ²_j] = N ∑_c τ_c ℓ(j, c) + N b + 1` for every SNP `j`.

## Sources

- S. Gazal, H. K. Finucane, N. A. Furlotte et al., "Linkage disequilibrium-dependent architecture of human complex traits shows action of negative selection", Nature Genetics 49 (2017), 1421–1427, https://doi.org/10.1038/ng.3954, equations (1) and (6)–(8) and the Online Methods quintile-heritability formula (preprint numbering).
