# Plate effect summation

With plate effects of common variance `v > 0` and positive gene means, these effects induce
positive within-plate covariance and invalidate independent-cell variance estimates. Summing
cells gives independent plate replicates with mean `n * μ` and
preserves the normalized expression contrast and its null hypothesis. Conditionally i.i.d.
negative-binomial counts of mean `a` and dispersion `φ > 0` have conditional variance of the
sum, given the plate effect, `n * a + n * φ * a²` and squared coefficient of variation
`1 / (n * a) + φ / n`, tending to zero.
Unequal effects of two expressed genes cannot both be removed by one factor for their cell.

The gene, group, cell and plate index sets are finite. Each group has a nonempty cell set,
so it has a nonempty plate for the null equivalence. Cells of group `g` are indexed by
`J g`, allowing different numbers of cells in different groups. With plate membership
`plate g`, the number `n` on a
plate is `(plateCells (plate g) k).card`. Counts are natural numbers almost surely. The
plate-effect model `IsPlateEffectModel` supplies the positive, mean-one effects, their
independence and finite second moments, and the conditional first and second moments.
Conditioning is on all latent effects, and the counts are also conditionally independent across
genes, groups and cells. Independent plate-generating noise `U`, measurable
with respect to the ambient σ-algebra `mΩ`, and the measurable local count maps `f` specify
independence of the count-generating mechanisms of
different plates, beyond the moment model. Joint independence of the latent plate vectors and
cell biases is explicit. Positive gene means and `v > 0` are required for strict covariance
positivity; strict underestimation requires two distinct sampled cells on one plate.

The fold change is the logarithm of a ratio of expected normalized counts. Library-size
normalization uses the model's latent bias sum, with integrability of the ratio; arbitrary
estimated library sizes are not specified by this model. The conditional NB clause conditions
on the single plate effect, and its limit is that of the CV formula at fixed conditional mean.
The null is constancy of `μ i` across groups. Real division is totalized at zero; comparisons
of normalized means use nonempty plates, and the NB clause uses nonempty samples.

## Sources

- A. T. L. Lun and J. C. Marioni, "Overcoming confounding plate effects in differential expression analyses of single-cell RNA-seq data", Biostatistics 18 (2017), Sections 2.1 and 3, https://doi.org/10.1093/biostatistics/kxw055. The model is that of Section 2.1, which describes the within-plate dependence qualitatively; Section 3.2 states that the variance of a sum of i.i.d. negative-binomial counts approaches that of a Poisson distribution. The covariance `μ² * v` and the variance and coefficient-of-variation formulas are computations from the model.
