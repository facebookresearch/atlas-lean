# First-step equations for an expected number of passengers

**First-step equations for an expected number of passengers** (Bozic, Gerold and Nowak 2016,
Methods, Eqs. (38)–(41)). For real `u` and `δ`, a set `S` of cell fractions and `m : ℕ → ℝ`, let
`μ_z = fractionLaw z δ`, for `0 ≤ δ < 1` the law, in the large-time model, of the eventual cell
fraction of a passenger with a surviving lineage that arose beside `z ≥ 1` other cells
(`PassengerMutationFraction.eventual_passenger_fraction`), and `p = 1 / (1 + δ)`. `m` solves the
first-step equations for the passengers whose eventual fraction lies in `S` when
`m 1 = u (1 - δ) μ_1(S) + m 2`, `m k = u (1 - δ) / (1 + δ) μ_k(S) + p m (k + 1) + (1 - p) m (k - 1)`
for every natural `k ≥ 2`, and `m k → 0` as `k → ∞`; `m 0` does not enter. The source writes
these equations for `S = (α, 1)`, the subclonal passengers above `α`, with `m k` the expected
number of these passengers when the process conditioned on non-extinction starts with `k` cells,
uses the same reasoning for `S = {1}`, the clonal passengers, and takes `m 1` as its expected
number. For `k ≥ 2` the equations use the probabilities `p` and `1 - p` that the process without
conditioning next divides or loses a cell.
