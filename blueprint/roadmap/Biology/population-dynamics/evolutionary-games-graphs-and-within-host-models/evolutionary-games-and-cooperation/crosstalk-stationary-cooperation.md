# Steady states of the crosstalk recursion are the solutions of a linear system

Let `N`
players have real weights `w i j` with `w i j = w j i ≥ 0` and `w i i = 0`, and let `γ`, `p i`,
`q i` be reals. Call a real state `y` a steady state when it is a fixed point of the crosstalk
recursion `crosstalkStep` with each previous co-player state `z i` equal to the average state
`ȳ i = averageState w y i`, that is, `crosstalkStep w γ p q y ȳ = y`. Then:

1. `y` is a steady state if and only if it solves the linear system `SolvesCrosstalkSystem`,
   `y i j - (1 - γ) (p i - q i) y j i - γ (p i - q i) ȳ j = q i` for every ordered pair `i ≠ j`
   with `w i j > 0`;
2. if `w i j = 0`, the recursion leaves `y i j` unchanged, whatever the states `y` and the
   previous co-player states `z`;
3. two states that agree at every pair with `w i j ≠ 0` are both steady states or neither: every
   value of an entry `y i j` with `w i j = 0` is stationary;
4. two such states both solve the linear system or neither: such `y i j` never enter it;
5. the number of ordered pairs `i ≠ j` with `w i j > 0`, which is the number of equations of the
   system, is `N (N - 1)` exactly when `w i j > 0` for all `i ≠ j`.

No other assumption is made: neither `∑_{i<j} w i j = 1`, nor `∑ l, w i l > 0`, nor
`p i, q i, γ ∈ [0, 1]`.

## Sources

- J. G. Reiter, C. Hilbe, D. G. Rand, K. Chatterjee and M. A. Nowak, Nature Communications 9 (2018), 555, Methods, Eqs. (1) and (2): item 1 is the source's passage from Eq. (1) to Eq. (2), for the pairs with `w i j > 0`; items 2 to 5 are derived here.
