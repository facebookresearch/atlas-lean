# Multinomial likelihood of leaf-pattern counts in the intron gain–loss model

For counts
`n x` of the leaf patterns `x : L → Fin 2` over the target sites, `patternLikelihood θ t₁ t₂ n` is
the multinomial mass function `multinomialReal (∑ x, n x) (leafPatternProb θ t₁ t₂) n`, with
`∑ x, n x` sites, cell probabilities `leafPatternProb θ t₁ t₂ x` and cell counts `n x`.

## Sources

- H. D. Nguyen, M. Yoshihama and N. Kenmochi, PLoS Computational Biology 1 (2005), e79, Methods, Equation 6.
