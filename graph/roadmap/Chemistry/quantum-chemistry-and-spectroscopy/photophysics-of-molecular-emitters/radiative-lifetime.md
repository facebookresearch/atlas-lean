# Radiative Lifetime

Radiative lifetime from the radiative rate constants: `1 / ∑ i ∈ S, k i`, the lifetime
the state would have if the radiative channels `S` were its only channels. Meaningful for
`0 < ∑ i ∈ S, k i`, which the comparison in `excitedStateLifetime_firstOrder` assumes;
with no radiative channel (`S = ∅`) or all radiative rate constants zero the sum is `0`
and Lean's division returns `0`, and the comparison is empty. Units as in
`excitedStateLifetime` (`s⁻¹` for `k`, `s` for the lifetime).
