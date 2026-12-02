# Bounds of the Kolmogorov–Smirnov connectivity statistics

For a drug profile ranking `r`
genes and a query signature of `s ≠ 0` genes whose ranks satisfy `1 ≤ V j ≤ r` for every `j`, as the
sorted ranks `1 ≤ V 0 < ⋯ < V (s - 1) ≤ r` of a signature do, the statistics
`a = max_{j < s} ((j + 1) / s - V j / r)` and `b = max_{j < s} (V j / r - j / s)` of the
Kolmogorov–Smirnov connectivity enrichment score satisfy `a ∈ [0, 1)`, `b ∈ (0, 1]` and
`a + b ≥ 1 / s`.

The statistics are those of Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, Cell
Discovery 6 (2020), 14, Methods, “Gene set enrichment analysis”, Eqs. (5) and (6).
