# LD correction of cross-population genetic correlation

For centered Gaussian causal
effects with covariance `σₖ² I` and cross-population second moment `ρ_b σ₁ σ₂ I`, the
large-sample joint-fit effects `gₖ = S_GG,k⁻¹ S_GA,k bₖ` satisfy
`ρ_g = ρ_b * tau M₁ M₂`. A nonzero factor permits recovery by division. Reference-panel
maps give the corrected estimate `ρHat_g / tau MHat₁ MHat₂`; its absolute value does not
decrease, and equal nonzero maps give the identity correction.

The positive standard deviations make explicit the nondegeneracy implicit in defining the
correlations.
`HasGaussianLaw` supplies almost-everywhere measurability and square integrability, including
for each coordinate. Centering makes the stated raw second moments the within-population
covariances. Both populations and both reference panels use the same SNP embedding `G`.
The correction of an estimate requires a nonzero factor for the estimated maps themselves.

This states the exact regression-map result, rather than the source's separate LD trace-ratio
approximation, which additionally treats genotyped effects as isotropic. It makes no convergence
claim for finite-sample regression, and no claim that the raw-correlation squared-LD bias
adjustment debiases the regression-map Frobenius products.

## Sources

- K. J. Galinsky, Y. A. Reshef, H. K. Finucane et al., "Estimating cross-population genetic correlations of causal effect sizes", Genetic Epidemiology 43 (2019), 180–188, https://doi.org/10.1002/gepi.22173, PMCID PMC6375794, Materials and Methods, "Genotype-phenotype model" and "Estimating ρ_g/ρ_b".
