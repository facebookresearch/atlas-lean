# Step 1 of GCATE: joint maximum likelihood

`(F̂, Ŵ₀, Γ̂₀)` is a feasible triple
(`IsJointMLEFeasible`) that minimizes the negative log-likelihood `L(X Fᵀ + W Γᵀ)` of the responses
`Y` over all feasible triples; `Θ̂₀ = X F̂ᵀ + Ŵ₀ Γ̂₀ᵀ` is the initial estimate of the natural
parameters.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3, Algorithm 1, step 1, problem (3.4).
