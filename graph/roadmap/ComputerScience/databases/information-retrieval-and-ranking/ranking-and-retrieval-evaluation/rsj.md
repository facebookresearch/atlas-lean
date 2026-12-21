# Rsj

The half-smoothed Robertson-Spärck Jones weight formula
`log ((N - n + 1/2) / (n + 1/2))` for natural counts `N` and `n`, with the natural logarithm
and no clipping. For `n ≤ N` the argument is positive, the probability reading of a term
occurring in `n` of `N` documents; sign and zero facts are proved separately by `rsj_neg_iff`
and `rsj_eq_zero_iff`, not here.
