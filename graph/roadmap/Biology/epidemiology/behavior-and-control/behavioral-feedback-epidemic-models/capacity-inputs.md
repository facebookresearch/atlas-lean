# Capacity Inputs

Inputs for (21): `u` is the capacity and `S` the susceptible fraction, not a vaccine stock.
The fields require `0 < u`, `S` continuous and antitone on `ℝ`, `0 < S 0`, `0 ≤ S t` for
every real `t`, and, at every `z` with `S z = 0`, `cumulativeCapacity u S x → ∞` as `x → z`
within `{x | 0 < S x}`. Extend the continuous nonincreasing curve to negative times by its
initial value if needed. The last field records the divergence `∫ u / S → ∞` from the proof
of Theorem 1 on approach to finite depletion through positive `S`. An upper bound on `S` is
not needed.
