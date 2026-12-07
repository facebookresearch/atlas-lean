# Rainfall-plot point

The rainfall plot of mutations at positions `p 0 < p 1 < ⋯` orders
the mutations genomically along the horizontal axis and shows the mutation at `p (i + 1)` at
height `log₁₀ (d i)`, where `d i = p (i + 1) - p i` is its intermutation distance; here the
horizontal coordinate is the position itself, so the point is `(p (i + 1), log₁₀ (d i))`. A
cluster of closely spaced mutations appears as a band below the bulk. For `d i ≤ 0`, which does
not occur for increasing positions, the height is `Real.logb 10 (d i)`, that is `log₁₀ |d i|`
for `d i < 0` and `0` for `d i = 0`.

## Sources

- S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*, Cell 149 (2012), 979–993, PMC3414841, Results, "Regional Hypermutation, Kataegis, Is Common in Breast Cancer", and Figure 3.
