# External Length

The **total external branch length** `E` of the genealogy of a sample of `n` genes under the
Λ-coalescent driven by the steps `ω`. The external branch of gene `i` runs from the leaf `i` to
the first merger involving `i`; while it lasts, `{i}` is a block of the partition. So, with `Y k`
and `S k` as in `totalLength`, `E = ∑_k #{B ∈ (Y k).parts | #B = 1} * S k`, the sum over the `k`
for which `Y k` has at least two blocks. As for `totalLength`, the sum is defined for every `ω`
and is a branch length of a genealogy for almost every `ω` under `inputMeasure Λ n`.
