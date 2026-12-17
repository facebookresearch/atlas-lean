# Recovery AUC as a sum of hit contributions

For each of `N ≥ 2` rankings on `G`
genes, query set `Q` and `0 < f ≤ 1`, a query gene at zero-based position `r` contributes
`⌊f * G⌋ - r` to the AUC, with natural-number subtraction (zero past the cutoff).
