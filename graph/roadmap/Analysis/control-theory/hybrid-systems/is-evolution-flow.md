# Evolution flow

A flow of the ODE system `sys` from `s` to `t` over duration `r`
with evolution domain `Q`: `r ≥ 0`; `φ 0 = s` and `φ r = t`; every `φ tm` with
`tm ∈ [0, r]` lies in `Q`; each variable outside `sys` keeps its initial value along `φ` on
`[0, r]`; and for every equation `x' = e` in `sys` and every `t₀ ∈ [0, r]`, `φ · x` has
derivative `e.eval (φ t₀)` at `t₀` within `[0, r]` (one-sided at `0` and `r`). Only the
restriction of the total path `φ` to `[0, r]` matters. For `r = 0` the derivative condition is
vacuous, so a flow of duration zero exists exactly when `s = t` and `s ∈ Q`. A variable named
twice in `sys` must satisfy both equations (cf. the raw `Cslib.DL.Program.ode` syntax).
