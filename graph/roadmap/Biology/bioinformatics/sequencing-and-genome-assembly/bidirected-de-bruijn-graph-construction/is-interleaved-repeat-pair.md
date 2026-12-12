# Interleaved pair of maximal repeats

`IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄` holds
when `(t₁, t₃, A)` and `(t₂, t₄, B)` are maximal repeated pairs of `s`
(`IsMaximalRepeatedPair`) and `t₁ + |A| ≤ t₂`, `t₂ + |B| ≤ t₃`, `t₃ + |A| ≤ t₄` and
`t₄ + |B| ≤ |s|`, so that the copies of `A` at `t₁`, of `B` at `t₂`, of `A` at `t₃` and of `B` at
`t₄` follow one another inside `s` without overlapping.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", where a pair of repeats, one at `t₁ < t₃` and the second at `t₂ < t₄`, is interleaved when `t₁ < t₂ < t₃ < t₄` or `t₂ < t₁ < t₄ < t₃`, drawn with disjoint copies in Figure 4.
