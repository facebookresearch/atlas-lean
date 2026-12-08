# Is Resting Synaptic State

A Tsodyks–Markram trajectory `(x, u)` with baseline utilization `U`, depression
recovery time `τD` and facilitation decay time `τF`, driven by the spike times
`spike k`, starting at rest: `x 0 = 1` and `u 0 = 0`. Both `x` and `u` are
right-continuous at every time `t ≥ 0`. At every time `t > 0` that is not a spike
time, `x` has derivative `(1 - x t) / τD` and `u` has derivative `-u t / τF`. At
each spike `spike k`, `x` and `u` have left limits `xMinus k` and `uMinus k` and
take the post-spike values `u (spike k) = uMinus k + U * (1 - uMinus k)` and
`x (spike k) = (1 - u (spike k)) * xMinus k`: utilization is updated before
resources are depleted.
