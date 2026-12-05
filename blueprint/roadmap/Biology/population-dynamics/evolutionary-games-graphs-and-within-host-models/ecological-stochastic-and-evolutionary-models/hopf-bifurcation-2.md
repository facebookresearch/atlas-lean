# Hopf bifurcation at the coexistence state as fear varies

Let the parameters `P` satisfy
the standing assumptions, and write `P_ω` for `P` with level of fear `ω`. Let `ω_H > 0`, and let
`ω ↦ E*(ω)` be continuous at `ω_H`, with `E*(ω)` a coexistence equilibrium of `P_ω` (both
coordinates positive) for every `ω` near `ω_H`. Suppose that the Jacobian `J` of `P_{ω_H}` at
`E*(ω_H)` has `tr J = 0` and `det J > 0`, and that `ω ↦ tr` of the Jacobian of `P_ω` at `E*(ω)`
has a nonzero derivative at `ω_H`. Then for every `ε > 0` there are a level of fear `ω` with
`|ω - ω_H| < ε` and a nonconstant periodic solution of the model with fear level `ω`, of period
within `ε` of `2π / √(det J)`, that stays within `ε` of `E*(ω_H)`.

The source states a Hopf bifurcation at "the unique" positive root `ω_H` of `tr J(E*) = 0` with
`det J(E*) > 0` (Theorem 3.4); such a root need not be unique, since at the source's Table 1
parameters there are two (Section 4.1), and its transversality proof needs the nonzero derivative
of the trace.

## Sources

- S. Saha, S. Pal and R. Melnik, Ecological Modelling 505 (2025), 111103, arXiv:2310.01392v3, Theorem 3.4, Eq. (13) and Appendix A.3.
