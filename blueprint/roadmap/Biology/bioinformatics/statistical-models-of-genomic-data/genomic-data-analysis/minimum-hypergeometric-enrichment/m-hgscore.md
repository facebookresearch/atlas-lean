# Minimum hypergeometric (mHG) score

For `N B : ℕ` and a label vector `v : Fin N → Bool`,
`mHG(v) = min_{1 ≤ n < N} HGT(b_n(v); N, B, n)`, the infimum in `WithTop ℝ` over the cutoffs
`1 ≤ n < N`, which is `⊤` when `N ≤ 1`, as there is then no cutoff. Here `b_n(v)` is the number of
ones among the first `n` entries of `v`, and `HGT(b; N, B, n)` is the hypergeometric upper tail
`upperTail (hypergeometric N n B hn hB).toMeasure b`, the probability of at least `b` marked items
in `B` draws without replacement from `N` items of which `n` are marked, when `hn : n ≤ N` and
`hB : B ≤ N`, and `0` otherwise. Eden, Lipson, Yogev and Yakhini (2007), Equations 2 and 3.
