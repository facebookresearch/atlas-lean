# Biexp Kernel

The bi-exponential synaptic conductance kernel
`g(t) = A / (τd - τr) * (exp (-t / τd) - exp (-t / τr))` for distinct rise and
decay time constants. Defined for all real inputs (with `x / 0 = 0` it is `0`
when `τr = τd`); the intended domain is `A > 0`, `τr > 0`, `τd > 0`,
`τr ≠ τd` and `t ≥ 0`.
