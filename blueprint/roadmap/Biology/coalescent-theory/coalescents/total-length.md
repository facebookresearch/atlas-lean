# Total Length

The **total branch length** `L` of the genealogy of a sample of `n` genes under the
Λ-coalescent driven by the steps `ω`. The chain starts from the partition into singletons `⊥`;
while it sits at its `k`-th state `Y k` (`ProbabilityTheory.ctmcJumpChain`), for the holding time
`S k` (`ProbabilityTheory.ctmcHoldingTime`), each of the `#(Y k).parts` blocks is a branch of the
tree. The tree ends at its root, when one block remains, so `L = ∑_k #(Y k).parts * S k`, the sum
over the `k` for which `Y k` has at least two blocks. The value is in `ℝ≥0∞`; a holding time is
`∞` at a state the chain never leaves, such as every state with at least two blocks when
`Λ = 0`. The sum is defined for every `ω`. It is the total branch length of a genealogy for almost
every `ω` under `inputMeasure Λ n`, for which the jump chain moves by mergers and stays at its
root once one block remains; for other `ω` it counts every state with at least two blocks, also
after the path leaves its root again.
