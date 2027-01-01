# Rare Count Law

`rareCountLaw N N₁ N₀ μ q γ f₀ n = countLaw ((n + 1) * N) ((n + 1) * N₁) ((n + 1) * N₀)
(μ / (n + 1)) (q / (n + 1)) γ (f₀ / (n + 1))`: the count law with every sample size multiplied
by `n+1`, the mutation rate, allele frequency and baseline penetrance divided by `n+1`, and the
relative risk `γ` unchanged.
