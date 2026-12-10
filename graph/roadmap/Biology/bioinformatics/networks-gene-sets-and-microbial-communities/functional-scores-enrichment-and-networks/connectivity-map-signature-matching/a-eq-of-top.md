# The statistic `a` of a signature at the top of the profile

For a drug profile ranking `r`
genes and a query signature of `s` genes with `0 < s ≤ r` that occupies the top `s` ranks, so that
its `(j + 1)`-th gene has the rank `V j = j + 1`, the statistic
`a = max_{j < s} ((j + 1) / s - V j / r)` of the Kolmogorov–Smirnov connectivity enrichment score
is `1 - s / r`.

The statistic is that of Y. Zhou, Y. Hou, J. Shen, Y. Huang, W. Martin and F. Cheng, Cell
Discovery 6 (2020), 14, Methods, “Gene set enrichment analysis”, Eq. (5).
