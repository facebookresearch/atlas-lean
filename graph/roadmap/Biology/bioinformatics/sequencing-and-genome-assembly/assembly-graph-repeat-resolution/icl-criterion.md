# ICL of a PPanGGOLiN fit

For parameters `θ` (the estimate `θ̂` in the source) over
genomes indexed by a finite type `G` with `N = card G`, and a presence/absence matrix
`X : Fin F → G → Bool`, this is `icl (logLik joint X θ) (paramDim K N) F t` with the posterior
membership probabilities `t i k = posterior joint θ (X i) k`. As in `bicCriterion`, the penalty
uses the shared-dispersion dimension `paramDim K N = K (N + 2)` (`Params.SharedDispersion`),
whether or not `θ` shares its dispersions.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Selection of the optimal number of partitions (K)".
