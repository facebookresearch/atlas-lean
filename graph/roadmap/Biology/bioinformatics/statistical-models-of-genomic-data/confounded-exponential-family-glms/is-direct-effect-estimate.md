# Step 3 of GCATE: direct effects and latent factors

`(B̂, Ẑ)` is a feasible pair
(`IsDirectEffectFeasible`) that minimizes the penalized objective `penalizedNegLogLik` over all
feasible pairs, with the latent coefficients `Γ̂` of step 2 and a penalty level `λ`. The latent
factors `Z` form an `n × r` matrix, as in (3.3).

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3, Algorithm 1, step 3, problem (3.5).
