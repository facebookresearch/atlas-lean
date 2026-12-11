# Posterior mean given the whole array

Let `Σ = WWᵀ + diag(ψ)` and let `X` be the observed
array with columns `xⱼ = Wzⱼ + εⱼ`. Conditioning `zⱼ` on the **whole matched array**, not just
column `j`, gives `E[zⱼ | X] = WᵀΣ⁻¹xⱼ`, the shared score of that column, almost surely. The other
observations disappear by the product law, even though views of a single observation need not be
independent. Together with `fittedScores_col` this is the matrix formula `WᵀΣ⁻¹X` at fixed
parameters.
