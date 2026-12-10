# Genetic Model

A linear genetic model for `n` observations of `p` SNPs on the probability space `(Ω, P)`: an
overall mean `μ` (`mean`), SNP effects `β` (`effect`), a standard deviation `σ ≥ 0` (`sigma`) and
a noise vector `ε : Ω → ℝⁿ` (`noise`) whose law under `P` is the multivariate Gaussian
`MVNₙ(0, σ² I)`.
