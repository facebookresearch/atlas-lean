# The statistic `b` of a signature at the bottom of the profile

For a drug profile ranking
`r` genes and a query signature of `s` genes with `0 < s ≤ r` that occupies the bottom `s` ranks,
so that its `(j + 1)`-th gene has the rank `V j = r - s + j + 1`, the statistic
`b = max_{j < s} (V j / r - j / s)` of the Kolmogorov–Smirnov connectivity enrichment score is
`1 - (s - 1) / r`.

The statistic is that of Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, Cell
Discovery 6 (2020), 14, Methods, “Gene set enrichment analysis”, Eq. (6).
