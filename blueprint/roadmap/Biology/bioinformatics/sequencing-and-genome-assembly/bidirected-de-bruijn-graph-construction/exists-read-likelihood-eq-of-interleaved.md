# Below the critical read length an interleaved pair makes two sequences equally likely

Let the sequence `s` carry an interleaved pair of maximal repeats `A` at `t₁, t₃` and `B` at
`t₂, t₄` (`IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄`: both are maximal repeated pairs of `s`,
and `t₁ + |A| ≤ t₂`, `t₂ + |B| ≤ t₃`, `t₃ + |A| ≤ t₄`, `t₄ + |B| ≤ |s|`), and let the read length
`L` satisfy `2 ≤ L`, `L ≤ |A| + 1` and `L ≤ |B| + 1`. Then some sequence `s'` differs from `s`,
has the same length, and satisfies `readLikelihood L s' R = readLikelihood L s R` for every list
`R` of words.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Theorem 1 and the sentence that reconstruction is not possible for read lengths below `L_crit`.
