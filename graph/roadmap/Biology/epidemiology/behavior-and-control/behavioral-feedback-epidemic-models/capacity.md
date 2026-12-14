# Capacity

Exogenous finite capacity: a rate `u` and a susceptible fraction `S` with `0 < u`,
`0 < S 0`, `0 ≤ S x` for `x ≥ 0`, and `0 < S y → 0 < S x` for `0 ≤ x ≤ y` (positivity of
`S` is an initial interval). The remaining fraction `survival` represents `exp (-∫ u/S)`:
`survival 0 = 1`, `survival` is continuous on `ℝ` and antitone and nonnegative on `[0, ∞)`,
and `0 < survival x ↔ 0 < S x` for `x ≥ 0`. Where `x ≥ 0` and `S x > 0`, it satisfies the
right-derivative law: its derivative within `[x, ∞)` at `x` is `-(u/S x)*survival x`. So
the scalar linear ODE holds up to depletion, and `survival` tends continuously to zero there
(the divergent cumulative capacity in Appendix C). No vaccination law, optimizer, or
expected-cost inequality is an input.
