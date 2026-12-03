# The estimate is almost surely positive when fewer than half of the markers carry a signal

**The estimate is almost surely positive when fewer than half of the markers carry a
signal.** In a common-inflation model with null scores `Z_k ∼ 𝒩(0, λ)`, let `s` be a finite set
of markers with statistics `T_k = (Z_k + μ_k)²`, and let `A` be a set of markers such that every
marker of `s` outside `A` carries no signal (`μ_k = 0`) and fewer than half of the markers of `s`
lie in `A` (`2 · #{k ∈ s | k ∈ A} < #s`); with `A` empty, this asks only that `s` be nonempty.
Then the genomic control inflation factor `λ̂ = median(T_k : k ∈ s) / m₁` is positive at
`P`-almost every sample point: every null score is almost surely nonzero, since `𝒩(0, λ)` with
`λ > 0` has no atoms, so more than half of the statistics are positive.
