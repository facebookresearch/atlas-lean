# Class of a gene family

For centroids `μ : Fin K → G → Bool` and the membership
probabilities `t : Fin K → ℝ` of one family, this is `partitionClass (μ k)` if
`assign t = some k`, and `shell` if `assign t = none`. The three class names are those of
Gautreau et al.; classifying an assigned family by the centroid of its partition is this
module's convention (see `partitionClass`).

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Partitioning of the P/A matrix" (the class names persistent, shell and cloud).
