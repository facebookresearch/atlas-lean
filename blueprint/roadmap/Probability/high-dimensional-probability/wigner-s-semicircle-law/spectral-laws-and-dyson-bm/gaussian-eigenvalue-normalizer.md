# Gaussian Eigenvalue Normalizer

The Gamma-product expression used as the normalizer in
`joint_eigenvalue_density_gaussian`: the rescaled Gaussian Selberg product, including the
scaling from `exp(-∑ xᵢ² / 2)` to `exp(-(β N / 4) ∑ xᵢ²)` and the factor `1 / N! `.
Under that theorem's hypotheses (`N ≥ 1`, `β ∈ {1, 2}`) this equals the chamber integral
of `betaEnsembleWeight` and is positive; for other parameters it is just this real-valued
formula.
