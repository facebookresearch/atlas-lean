# Distinct Scan

Pair the supplied starts `is` and incoming LCP lengths `ds` in order. Return `(c, v)`,
where `c` counts pairs `(i, d)` satisfying `d < k` and `k ≤ n - i`, and `v` is the number of
pairs visited. Stop at the shorter input. For a text of length `n`, its suffix array and
`0 :: lcpArray s` supply the starts and incoming lengths; the first row has no predecessor.
