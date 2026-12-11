# A sequence with an interleaved pair of maximal repeats has a confusable partner

Let the
sequence `s` carry an interleaved pair of maximal repeats `A` at `t₁, t₃` and `B` at `t₂, t₄`
with pairwise disjoint copies, and let the read length `L` satisfy `2 ≤ L`, `L ≤ |A| + 1` and
`L ≤ |B| + 1`, so that no read reaches across a copy. Then some sequence `s'` differs from `s`,
has the same length, and has `kmers L s'` a permutation of `kmers L s`: the same reads of length
`L` at all starting positions, with the same multiplicities.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Figure 4 and Theorem 1, where the segments lying between two interleaved repeats are swapped to produce another sequence of the same length.
