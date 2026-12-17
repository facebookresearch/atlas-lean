# Partition Cov

The covariance matrix `Σ = ∑ᵢ σᵢ Kᵢ + σₑ M` of the partitioned model, where
`Kᵢ = Xᵢ Xᵢᵀ / pᵢ` is the genetic relationship matrix (`GREML.grm`) of the `pᵢ` SNPs of
category `i` and `M = I − n⁻¹ 1 1ᵀ` is the centring matrix (`centeringMatrix`).
