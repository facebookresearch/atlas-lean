# Excited State Lifetime

Lifetime of an excited state from its first-order rate constants: `1 / ∑ i, k i`.
Meaningful for `0 < ∑ i, k i`, which `excitedStateLifetime_firstOrder` assumes; for
`∑ i, k i = 0` (in particular with no decay channel) Lean's division returns `0`.
As in `Chemistry.Kinetics.rateGroup`, quantities are numerical values in consistently chosen
units (`s⁻¹` for each `k i`, `s` for the lifetime); dimensions are not tracked.
