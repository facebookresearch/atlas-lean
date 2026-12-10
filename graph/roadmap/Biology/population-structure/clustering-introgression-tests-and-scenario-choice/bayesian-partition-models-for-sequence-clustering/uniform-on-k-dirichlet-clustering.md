# Uniform On K dirichlet clustering

The hierBAPS model for aligned sequences: the cluster count is uniform on `1,…,K`,
conditionally each unlabeled partition is uniform, and integrating independent Dirichlet
frequency vectors gives the displayed Gamma-product likelihood and a normalized posterior
proportional to likelihood times prior. Variant counts are derived from the observations;
the conditional likelihood is a product of individual categorical probabilities and contains
no multinomial count coefficients. The hypotheses require `1 ≤ K ≤ n`, nonempty site
alphabets (represented as `Fin (r j + 1)`), and strictly positive Dirichlet parameters.

The Stirling partition counts satisfy the alternating-sum formula and are strictly increasing
up to their least maximizer on `1,…,n`, then nonincreasing. Per-partition prior mass strictly
decreases with the number of blocks up to that least maximizer. Restricting to a first-stage block
cannot add polymorphic sites. The source describes improved resolution of nested lineages
and stochastic posterior maximization as biological and computational context; neither an
unconditional power improvement nor convergence of a search algorithm is asserted here.

## Sources

- L. Cheng, T. R. Connor, J. Sirén, D. M. Aanensen, and J. Corander, "Hierarchical and spatially explicit clustering of DNA sequences with BAPS software", Molecular Biology and Evolution (2013), Materials and Methods and Results, https://doi.org/10.1093/molbev/mst028.
