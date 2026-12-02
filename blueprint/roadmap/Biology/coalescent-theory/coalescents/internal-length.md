# Internal Length

The **total internal branch length** `I` of the genealogy of a sample of `n` genes under the
Λ-coalescent driven by the steps `ω`: the total length of the branches that subtend at least two
genes, the blocks that have already taken part in a merger. With `Y k` and `S k` as in
`totalLength`, `I = ∑_k #{B ∈ (Y k).parts | 2 ≤ #B} * S k`, the sum over the `k` for which `Y k`
has at least two blocks. As for `totalLength`, the sum is defined for every `ω` and is a branch
length of a genealogy for almost every `ω` under `inputMeasure Λ n`. The identity `I + E = L` is
`internalLength_add_externalLength`.
