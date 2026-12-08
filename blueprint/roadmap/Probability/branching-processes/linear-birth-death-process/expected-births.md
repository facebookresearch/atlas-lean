# Expected number of births on `(0, T)`

For per-capita birth rate `b`, death rate `d` and
`x` individuals at time `0`, `expectedBirths b d T x` is `B(T) = ∫₀ᵀ b m(t) dt`, where
`m(t) = ∑_y y p(x → y, t)` is the mean size at time `t` and `p(x → y, t)`
(`transitionProb b d t x y`) is the probability that the linear birth–death population started
from `x` individuals has `y` individuals at time `t`; for `0 ≤ b`, `0 ≤ d` and `0 ≤ t`,
`m(t) = x e^{(b-d)t}` (`hasSum_mul_transitionProb`). Each individual gives birth at rate `b`, and
`B(T)` is taken as the expected number of birth events on `[0, T]`. Meaningful for `0 ≤ b`,
`0 ≤ d` and `0 ≤ T`.
