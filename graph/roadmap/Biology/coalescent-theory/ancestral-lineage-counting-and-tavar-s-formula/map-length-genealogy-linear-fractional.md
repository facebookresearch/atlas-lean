# The law of the number of kept tips

Under the hypotheses of
`genealogy_linearFractional`, the number `K` of kept tips of generation `T` (the length of the
genealogy) is `0` with probability `1 - s_T` and `n ≥ 1` with probability
`s_T F T (1 - F T) ^ (n - 1)`. So, when `s_T > 0`, as for `0 < r` and `0 < y`
(`toReal_map_length_genealogy_linearFractional_div`), given `K ≥ 1` it is geometric on
`{1, 2, …}` with failure probability `1 - F T`, which is the law of `N_T = min {i ≥ 1 | H_i > T}`
for i.i.d. branch lengths `H_i` with tail `F` (a fact that this theorem does not state). For
`y = 0`, and for `r = 0` at `T ≥ 1`, `K = 0` almost surely.
