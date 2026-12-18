# Sample spectrum given the cell tree

`sampleCount N₀ b d ν t n m ω ∈ ℝ≥0∞` is the sum,
over the pairs `(c, j)` with `MutatedBy N₀ b d ν t ω (c, j)`, of
`ENNReal.ofReal (hypergeometricReal Z(t) (familySize c) n m)`, the hypergeometric probability
`C(familySize c, m) C(Z(t) - familySize c, n - m) / C(Z(t), n)` (`0` for `m > n`) that exactly
`m` of `n` cells drawn without replacement from the `Z(t) = popSize N₀ b d t` cells alive at time
`t` descend from `c`, with `familySize c` evaluated at time `t`.
