# The law of the line count of the killed ancestral selection graph

**The law of the line count of the killed ancestral selection graph** (Baake, Cordero and
Hummel 2018, Definition 1 and eq. (4.1)) for the selection rate `s`, the mutation rate `u` and the
probability `ν₀` that a mutation produces type `0` (`ν₁ = 1 - ν₀`), started from `n` lines: every
line branches at rate `s`, is pruned at rate `u ν₁`, and at rate `u ν₀` per line the process is
sent to the cemetery `Δ`, so that the line count `R` jumps from `k` to `k + 1` at rate `k s`, to
`k - 1` at rate `k u ν₁` and to `Δ` at rate `k u ν₀`. The family `p t m`, `m ∈ ℕ`, is a law of
`R_t` given `R_0 = n` when it solves the forward equations of this chain with values in `[0, 1]`
(`MathlibExt.Probability.KilledLinearBirthDeath.IsForwardSolution` with birth rate `s`, death rate
`u ν₁` and killing rate `u ν₀`); the cemetery carries the mass `1 - ∑ m, p t m`. For `s ≥ 0`,
`u ≥ 0` and `ν₀ ∈ [0, 1]` such a family exists for each `n`, and two of them agree at every time
`t ≥ 0` (`MathlibExt.Probability.KilledLinearBirthDeath.exists_isForwardSolution`,
`MathlibExt.Probability.KilledLinearBirthDeath.IsForwardSolution.eq`).
