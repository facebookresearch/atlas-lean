# Posterior law of the score

Let `Σ = WWᵀ + diag(ψ)` and `A = WᵀΣ⁻¹`. In the
model `x = Wz + ε` with independent standard Gaussian `z` and Gaussian noise `ε ∼ N(0,diag(ψ))`,
all `ψᵢ > 0`, the conditional law of `z` given the entire column `x` is `N(Ax, I − AW)` for almost
every `x` under its observed law.
