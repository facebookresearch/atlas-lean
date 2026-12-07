# Mutation process at a position

The generator `γ (𝟙 (w i)ᵀ - 1)` of the substitution
process at position `i` of a binding site: mutations occur at rate `γ`, and a mutation fixes base
`a` with probability `w i a`, so the base moves from `b` to `a ≠ b` at rate `γ * w i a`
(`mutationRate_apply`). This is the equal-input generator
`ProbabilityTheory.equalInputRate (w i) γ`, Felsenstein's F81 model with equilibrium `w i`.

## Sources

- Siddharthan, Siggia and van Nimwegen (2005), doi:10.1371/journal.pcbi.0010067, Materials and Methods, "Derivation of P(W|w) under the evolutionary model" (bases mutate at a constant rate `γ`, and selection fixes a mutation to `a` with probability `w_{a i}`).
