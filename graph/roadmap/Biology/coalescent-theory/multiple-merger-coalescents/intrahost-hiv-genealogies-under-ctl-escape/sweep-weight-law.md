# The law of the sweep weight `Γ^{(i)}`

**The law of the sweep weight `Γ^{(i)}`** (Leviyang 2012, Eq. (3.14)):
`Γ^{(i)} = e^{2 W₁} W₂ B` for independent `W₁, W₂` exponential with mean `1` and `B` Bernoulli with
success probability `p = survivalProb e Δk i`. It is written as the mixture of the point mass at
`0` (the case `B = 0`), with weight `1 - p`, and of the law of `e^{2 W₁} W₂` (the case `B = 1`),
with weight `p`; the weights are `ENNReal.ofReal (1 - p)` and `ENNReal.ofReal p`.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Eq. (3.14).
