# Renewal model with a gamma prior on the reproduction number

The parameters of the
renewal model of daily incidence with a gamma prior on the reproduction number of each look-back
window: serial-interval weights `w_u ≥ 0` (only the `w_u` with `u ≥ 1` are read, and they need not
sum to `1`), the prior `Gam(a, 1/c)` of shape `a > 0` and scale `1/c` (rate `c > 0`), and the
window length `k`.

## Sources

- Parag, Donnelly, Jha and Thompson (2020), Methods (serial-interval probabilities `w_u`, the `Gam(a, 1/c)` prior and the look-back window of length `k`); allowing weights that do not sum to `1` is original to this formalization.
