# Parameters

Parameters held fixed under a change of synchronization scale for `N > 0` neurons.
The real constants are the time multiplier `τ`, slow factor `ε`, growth and reset rates
`δ, γ`, electrical coefficients `a₁, a₂`, basal and reset-trigger calcium levels `caBas, caDesyn`,
and positive calcium relaxation time `τCa`. Each neuron has a speed `k` and input weight `η`.
The real functions `fall`, `rise` and `reset` give calcium feedback, calcium influx and the
reset gate. They are unrestricted, allowing both a sigmoid and a sharp switch for `reset`.
