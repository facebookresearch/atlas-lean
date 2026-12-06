# Rate Matrix

The **rate matrix of the Λ-coalescent** on the partitions of a sample of `n` genes: from a
partition `π` with `b` blocks, the rate of moving to a partition `π'` obtained by merging one set
of `k ≥ 2` blocks (`IsMultiMerge π π'`, with `k = b + 1 - #π'.parts`) is Pitman's merger rate
`λ_{b,k}` (`LambdaCoalescent.mergerRate Λ b k`); every other off-diagonal entry is `0`, and the
diagonal entry is minus the sum of the off-diagonal entries of its row. That this diagonal entry
is `-λ_b` is a consequence, `rateMatrix_self`.
