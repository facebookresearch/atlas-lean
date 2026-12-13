# Run of short intermutation distances

`IsShortGapRun p i k x` says that the `k`
consecutive intermutation distances `d i, d (i + 1), …, d (i + k - 1)` of positions `p` are all at
most `x`: the `k + 1` mutations at `p i, …, p (i + k)` form a cluster of spacing at most `x`, the
pattern in which kataegis appears on a rainfall plot. For `k = 0` it always holds.

## Sources

- S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*, Cell 149 (2012), 979–993, PMC3414841, Results, "Regional Hypermutation, Kataegis, Is Common in Breast Cancer".
