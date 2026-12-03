# Evolution flow

A flow of the ODE system `sys` from `s` to `t` over duration `r`
with evolution domain `Q`: `r ≥ 0`; `φ 0 = s` and `φ r = t`; every `φ tm` with
`tm ∈ [0, r]` lies in `Q`; each variable outside `sys` keeps its initial value along `φ`;
and for every equation `x' = e` in `sys`, `φ · x` has derivative `e.eval (φ t₀)` at every
`t₀ ∈ [0, r]`. Here `Q` is the denotation of the evolution-domain formula, `φ` is total
but constrained only on `[0, r]`, and a variable named twice must satisfy both
equations (cf. the raw `Cslib.DL.Program.ode` syntax).
