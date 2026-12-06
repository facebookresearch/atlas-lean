# Bellman Step

One step of the recursion for physician `i`'s value in E-state `k`, given values `v₁` and
`v₂` in E-states `k - 1` and `k - 2`: `(uᵢ(k) + P₁(k) v₁ + P₂(k) v₂) / (1 - P₀(k))`, where
`uᵢ(k)` is the immediate payoff and `P₂`, `P₁`, `P₀` are the probabilities that both, exactly
one and neither physician treats. This solves the Bellman equation for the self-loop in which
neither treats.
