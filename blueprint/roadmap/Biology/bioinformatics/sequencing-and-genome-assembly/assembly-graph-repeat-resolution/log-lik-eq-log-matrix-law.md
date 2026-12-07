# The log-likelihood is the log-probability of the matrix

For parameters `θ`, a number
`F` of families and a matrix `X : Fin F → G → Bool` whose rows all have nonzero probability
`∑ k, joint θ (X i) k ≠ 0`, the log-likelihood
`logLik joint X θ = ∑ i, log (∑ k, joint θ (X i) k)` equals `log ((θ.matrixLaw F).real {X})`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)", log-likelihood display.
