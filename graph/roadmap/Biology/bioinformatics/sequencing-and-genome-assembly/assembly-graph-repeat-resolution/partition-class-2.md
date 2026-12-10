# Class of a partition from its centroid

A centroid `μ : G → Bool` gives `persistent`
if `μ j = true` for every genome `j`, otherwise `cloud` if `μ j = false` for every `j`, and
`shell` otherwise. With no genomes the first condition holds and the class is `persistent`.
The three class names are those of Gautreau et al.; this classification rule by the centroid is
this module's convention, whereas the source labels the partitions by position.

## Sources

- Gautreau et al. (2020), PLoS Comput. Biol. 16(3), e1007732, Materials and Methods, "Modeling the P/A matrix via a multivariate Bernoulli Mixture Model" (the class names persistent, shell and cloud).
