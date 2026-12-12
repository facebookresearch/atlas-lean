# Family Length

The **total length `ℓ_{n,b}` of the branches that subtend exactly `b` of the `n` sampled
genes**, for the Λ-coalescent driven by the steps `ω`. While the jump chain sits at its `k`-th
state `Y k` (`ProbabilityTheory.ctmcJumpChain`), for the holding time `S k`
(`ProbabilityTheory.ctmcHoldingTime`), each block of `Y k` with `b` genes is a branch subtending
those `b` genes, so `ℓ_{n,b} = ∑_k #{B ∈ (Y k).parts | #B = b} * S k`, the sum over the `k` for
which `Y k` has at least two blocks (the tree ends at its root). The value is in `ℝ≥0∞`; a
holding time is `∞` at a state the chain never leaves. The sum is defined for every `ω`; as for
`LambdaPartitionCoalescent.totalLength`, it is a branch length of the genealogy for almost every
`ω` under `inputMeasure Λ n`, and then, for `b < n`, `ℓ_{n,b} = ∫₀^∞ C_{n,b}(t) dt` with
`C_{n,b}(t)` the number of blocks of size `b` at time `t` (the reading of the model, not proved
here). For `b = 1` it is the external length (`familyLength_one`), and for `b ≥ n` it is `0`
(`familyLength_eq_zero_of_le`).
