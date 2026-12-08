# ICL is BIC minus the posterior entropy

For parameters `θ` and a presence/absence matrix
`X : Fin F → G → Bool`, `iclCriterion θ X = bicCriterion θ X - postEntropy joint X θ`, where
`postEntropy joint X θ = -∑ i, ∑ k, t i k * log (t i k)` with
`t i k = posterior joint θ (X i) k`.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)" (ICL as BIC penalized by the entropy).
