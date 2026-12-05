# Prior Density

The unnormalised joint density in equation (7) of Astle, De Iorio, Richardson and
Stephens, extended by zero outside the positive precision support. The `p` coefficient
indices flatten the wavelet locations and scaling levels; `level` retains the association
with the level-specific hyperparameters `c` and `d`. The linear map `synthesis` represents
`𝒲⁻¹ : ℝᵖ → ℝⁿ`, allowing different coefficient and data dimensions.

## Sources

- "A Bayesian Model of NMR Spectra for the Deconvolution and Quantification of Metabolites in Complex Biological Mixtures", Section 2, equation (7), https://doi.org/10.48550/arXiv.1105.2204.
