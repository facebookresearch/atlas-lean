# The genealogy of one ancestor's family in a linear-fractional Galton–Watson tree

**The genealogy of one ancestor's family in a linear-fractional Galton–Watson tree** (the
finite-tree part of Lambert–Popovic 2013, Proposition 5.1, and of Cardona-Tobón–Palau 2026,
Proposition 2.1 and Lemma 2.3, whose i.i.d. claims for the whole population this does not state).
Let the offspring law be `(p, r)`-linear fractional with `0 < p < 1`, `0 ≤ r ≤ 1`, `p ≠ r`, and
keep each tip of generation `T` independently with probability `y ∈ [0, 1]` (`keep true = y`;
`y = 1` keeps them all). Write `F n = cppTail p r y n` for the expression
`(r - p) / (y (1 - p) m ^ n - (y (1 - p) - (r - p)))`, `m = r / p`, which for these parameters is
the tail of a law on `{1, 2, …, ∞}` (a fact that this theorem does not state), and
`s_T = y m ^ T F T`. Then no tip is kept with probability `1 - s_T`, and the genealogy of the kept
tips is `τ = [T, x₁, …, x_{n-1}]` with probability `s_T` times the probability
`F T ∏ (F (x_i - 1) - F x_i)` that the coalescent point process with i.i.d. branch lengths of tail
`F`, stopped at depth `T`, has these node depths (`cppTreeProb`, `measure_cppTree_eq`). So, when
`s_T > 0`, as for `0 < r` and `0 < y` (`toReal_genealogy_linearFractional_div`,
`toReal_genealogy_linearFractional_div_eq_measure`), the genealogy of the kept tips given that a
tip is kept has the law of the first stopped block of that coalescent point process. For
`y = 0`, and for `r = 0` at `T ≥ 1`, `s_T = 0`: almost surely no tip is kept, and there is no
conditional law.
