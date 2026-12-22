# LD correction of cross-population genetic correlation

For Gaussian causal effects with raw second moments `σₖ² I` and cross-population raw second moment
`ρ_b σ₁ σ₂ I`, with invertible genotyped LD blocks and nonzero population regression maps
`Mₖ = S_GG,k⁻¹ S_GA,k`, the large-sample joint-fit effects `gₖ = Mₖ bₖ` satisfy
`ρ_g = ρ_b * tau M₁ M₂` and `|tau M₁ M₂| ≤ 1`, where `geneticCorrelation` (`ρ_g`) is the normalized
uncentered expected dot product. When `tau M₁ M₂ ≠ 0`, division recovers `ρ_b = ρ_g / tau M₁ M₂`.
Reference-panel maps with invertible genotyped blocks and `tau MHat₁ MHat₂ ≠ 0` give the corrected
estimate `ρHat_g / tau MHat₁ MHat₂`; its absolute value does not decrease, and equal nonzero maps
give the identity correction.

The positive root-mean-square scales `σ₁, σ₂ > 0`, invertible genotyped blocks, and nonzero
population maps ensure nondegeneracy of the uncentered correlation and `tau`. `HasGaussianLaw`
supplies almost-everywhere measurability and square integrability, including for each coordinate.
Centering is not assumed: only under the extra zero-mean assumption do these raw second moments
equal covariances and `σ₁, σ₂` equal standard deviations. Both populations and both reference
panels use the same SNP embedding `G`. The correction of an estimate requires `tau MHat₁ MHat₂ ≠ 0`
for the estimated maps themselves.

This states the exact regression-map result, rather than the source's separate LD trace-ratio
approximation, which additionally treats genotyped effects as isotropic. It makes no convergence
claim for finite-sample regression, and no claim that the raw-correlation squared-LD bias
adjustment debiases the regression-map Frobenius products.

## Sources

- K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., "Estimating cross-population genetic correlations of causal effect sizes", Genetic Epidemiology 43 (2019), 180–188, https://doi.org/10.1002/gepi.22173, PMCID PMC6375794, Materials and Methods, "Genotype-phenotype model" and "Estimating ρ_g/ρ_b".
