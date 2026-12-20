# Format membership check

Under `1 ≤ p` and `qmin ≤ qmax` it decides
`IsFloatIn p qmin qmax x` (see `floatOk_eq_true_iff`); at an empty format
(`qmax < qmin`) it can return `true` for non-members
(e.g. `floatOk 3 1 0 0 = true` and `floatOk 3 1 0 2 = true`).
