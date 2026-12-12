# Single-species weights of species `i` in the minimal May–Leonard model

For real `r`, `Ω`
and a species `i`, the function on `ℕ³` that is `(r Ω)^{N_i} / (N_i! (e^{r Ω} - 1))` when
`N_i ≥ 1` and `N_{i+1} = N_{i+2} = 0`, and `0` at every other state:
`(r Ω)^{N_i} / (N_i! (e^{r Ω} - 1)) δ(N_{i+1}) δ(N_{i+2})` for `N_i ≥ 1`. Its denominator vanishes
only when `r Ω = 0`, where Lean's `x / 0 = 0` applies.

## Sources

- N. W. Barendregt, P. J. Thomas, J. Math. Biol. 86 (2023), 30, Proposition 2, Eq. (15).
