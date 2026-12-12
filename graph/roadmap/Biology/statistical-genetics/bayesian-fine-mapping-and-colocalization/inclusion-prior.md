# Inclusion Prior

Prior probability that SNP i is causal under the logistic annotation model: Real.sigmoid (γ
none + ∑ k, γ (some k) * (if a i k then 1 else 0)), that is 1 / (1 + exp (-(γ₀ + ∑ₖ γₖ aᵢₖ))), where
γ none is the intercept, γ (some k) the effect of annotation k, and a i k (read as 1 or 0) says
whether SNP i carries annotation k.
