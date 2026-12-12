# Rate of change of the rock–paper–scissors reweighted relative entropy

For losses `aᵢ > 0`
and wins `bᵢ > 0`, let `x` solve the replicator equation of `A = rpsMatrix a b` for `t ≥ 0`, and let
`t ≥ 0` with every `xᵢ(t) > 0`. Then `s ↦ V(x(s))` (`lyapunovFunction a b`) has derivative
`-(det A / 2) (∑ⱼ xⱼ(t) / uⱼ) ∑ᵢ (T(x(t))ᵢ - T(n)ᵢ)²` at `t`, for the weights `u`, the map `T` and
the rest-point weights `n = restWeight a b` of `lyapunovFunction`.

## Sources

- derived here.
