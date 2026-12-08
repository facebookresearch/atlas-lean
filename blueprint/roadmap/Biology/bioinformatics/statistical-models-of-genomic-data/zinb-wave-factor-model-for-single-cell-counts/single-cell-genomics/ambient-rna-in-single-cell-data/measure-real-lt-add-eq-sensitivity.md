# The sensitivity is the probability of a call

For `N`, `A`, `pCell`, `pAmb`, a level `f`
and independent counts `B₁ ~ Bin(N - ambientReads N A, pCell)` and
`B₂ ~ Bin(ambientReads N A, pAmb)` under `μ`,
`μ {ω | infectionThreshold N pAmb f < B₁ ω + B₂ ω} = sensitivity N A pCell pAmb f`.
