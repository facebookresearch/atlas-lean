# Population site frequency spectrum (Theorem 1)

For the process started from one cell
with division rate `b` and death rate `d`, `0 ≤ d < b`, and neutral mutations at rate `ν > 0`,
under `mutationNoiseLaw` conditioned on persistence of the cell tree, and for `0 < x < 1`: the
expected number `F_t(x)` of mutations carried at time `t` by more than a fraction `x` of the
cells (`aboveCount 1 b d ν t x`) tends to `ν / ((b - d) x)` as `t → ∞`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Eq. (1) and Theorem 1 (`F(x) = ν / (γ x)`, time measured so that `a₀ = b = 1`, `γ = λ₀ = b - d`), and its proof in Section 2.
