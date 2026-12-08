# Reweighted relative entropy of the rock–paper–scissors game

For losses `a`, wins `b` and
a state `x`, the value `V(x) = ∑ᵢ wᵢ (log wᵢ - log T(x)ᵢ)` (`Replicator.relEntropy w (T x)`),
where `T(y)ᵢ = (yᵢ / uᵢ) / ∑ⱼ yⱼ / uⱼ` for the weights
`u = (b₂ b₃ + a₂ b₃ + a₂ a₃, b₃ b₁ + a₃ b₁ + a₃ a₁, b₁ b₂ + a₁ b₂ + a₁ a₂)`, and `w = T(n)` for
`n = restWeight a b`, with Lean indices `0, 1, 2` for strategies `1, 2, 3`. Here `y / 0 = 0`,
`log 0 = 0` and `log y = log |y|`.

## Sources

- derived here.
