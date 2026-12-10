# Scad Objective

`∑ₖ (rₖ − ∑_{j ∈ s} Z_{kj} βⱼ)² + ∑_{j ∈ s} scadPenalty lam gamma |βⱼ|`: the residual sum of
squares of `r` on the columns of `Z` in `s`, with no intercept, plus the SCAD penalties of those
coefficients.
