# Exchanging the gaps of two interleaved repeats

Let a word read
`c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂`, so that the factor `A` occurs once before each
of the two occurrences of the factor `B` and the two pairs of occurrences interleave, and let
`L` satisfy `1 ≤ L`, `L - 1 ≤ |A|` and `L - 1 ≤ |B|`. Exchanging the gap `x` between the first
occurrence of `A` and the first occurrence of `B` with the gap `z` between the second ones
permutes the list `kmers L` of length-`L` factors: the two words have the same `L`-mers with the
same multiplicities.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Figure 4 and Theorem 1, where the segments lying between two interleaved repeats are swapped.
