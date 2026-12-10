# Sensitivity Var

`s_θ (f, T)` (2.9): the sensitivity random variable. The sum over `k` adds the time
integral of `∂λ/∂θ · Δf` and the terms `∂λ/∂θ · R_θ` at firing epochs `σ i < T` of the
time-change representation, with `σ 0 = 0`. An epoch `i > 0` counts when the previous state
has nonzero total propensity, even if the firing leaves the state unchanged. This includes
the firing entering an absorbing state and excludes subsequent fictitious self-loop epochs.
