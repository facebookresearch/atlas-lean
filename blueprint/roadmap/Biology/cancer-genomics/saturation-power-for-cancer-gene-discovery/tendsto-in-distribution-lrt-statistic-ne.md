# Chi-square limit of the dN/dS likelihood ratio test with one truncating ratio

**Chi-square limit of the dN/dS likelihood ratio test with one truncating ratio** (Wilks'
theorem). Let every cell `(i, k)` have `L (i, k) > 0` sites, and for `m = 0, 1, 2, …` let the
counts follow the Poisson dN/dS model (`countLaw`) with `m L (i, k)` sites and a neutral
parameter `θ` (`ω_m = ω_n = ω_e = 1`, any `t > 0` and relative rates `r`). Let `Λ_m` be the
likelihood ratio statistic `2 (sup_{ω_n = ω_e} ℓ - sup_{ω ≡ 1} ℓ)` of the counts at the sites
`m L` (`lrtStatistic` of `neutral` against `truncating`, suprema over all parameters of each
hypothesis). Then, as `m → ∞`, `Λ_m` converges in distribution to the chi-square law with `2`
degrees of freedom (`chiSquareMeasure 2`).

## Sources

- I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21 (PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection".
