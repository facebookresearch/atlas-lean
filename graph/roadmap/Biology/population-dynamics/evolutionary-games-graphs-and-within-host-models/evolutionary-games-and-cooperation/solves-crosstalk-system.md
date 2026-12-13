# Linear system of the crosstalk model

For real weights `w i j`, a real crosstalk rate `γ`
and real numbers `p i` and `q i` (the parameters of player `i`'s reactive strategy) of `N`
players, real states `y i j` solve the linear system of the crosstalk model when
`y i j - (1 - γ) (p i - q i) y j i - γ (p i - q i) ȳ j = q i`
for every ordered pair `i ≠ j` with `w i j > 0`, where `ȳ j = averageState w y j`. There is one
equation for each such pair, and none for `i = j` or for a pair with `w i j ≤ 0`.

## Sources

- J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications 9 (2018), 555, Methods, Eq. (2), which the source writes for all `N (N - 1)` ordered pairs `i ≠ j`; the restriction to the pairs with `w i j > 0`, for which the source's division by `w i j` is valid, is made here.
