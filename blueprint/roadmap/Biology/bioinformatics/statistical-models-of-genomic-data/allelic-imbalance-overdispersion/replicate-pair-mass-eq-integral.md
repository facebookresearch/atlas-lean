# The replicate-pair law is the simulated law

The probability that the two replicates have
`j₁` and `j₂` maternal reads is that of drawing a success probability `p` from the mixture
`ω₁ Beta(α₁, α₁) + ω₂ Beta(α₂, α₂)` and then two independent `Bin(c, p)` counts `j₁` and `j₂`,

`∑ₖ ωₖ ∫ b(j₁, p) b(j₂, p) dBeta(αₖ, αₖ)(p)`,

where `b(j, p) = C(c, j) p ^ j (1 - p) ^ (c - j)` is the binomial mass.
