# Fraction of cells with an infinite line of descent (Eq. (2))

For the cell tree started
from one cell with division rate `b` and death rate `d`, `0 ≤ d < b`, under `noiseLaw 0`
conditioned on persistence (`Persists 1 b d`), and for every `ε > 0`: the conditional probability
that `|Y(t) / Z(t) - (b - d) / b| > ε`, where `Y(t)` (`immortalCount`) is the number of cells
alive at time `t` with an infinite line of descent and `Z(t)` (`popSize`) the number of cells
alive at time `t`, tends to `0` as `t → ∞`.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.1, Eq. (2) (`Y₀(t) / Z₀(t) → γ = λ₀ / a₀` in probability, here `a₀ = b`, `λ₀ = b - d`); N. O'Connell, J. Appl. Probab. 30 (1993).
