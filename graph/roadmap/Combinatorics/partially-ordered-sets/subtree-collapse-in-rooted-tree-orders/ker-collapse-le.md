# An antichain reduction is coarser than the collapse onto one of its nodes

Let `X` be a
rooted tree (the ancestors of every node form a chain), let `A B : ι → X` be families with
`B ≤ A` in which no `B i` is a strict ancestor of a `B j`, and let `i₀` be an index. Then
`collapse (B i₀) (A i) = collapse (B i₀) (A j)` implies `B i = B j`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the proof of Proposition 1).
