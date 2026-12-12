# Space-time field with derivative fields

A field `val(t, x)` with a time derivative
field `dt`, a spatial gradient field `grad` and a spatial Hessian field `hess`, where
`hess t x v` stands for the gradient of `x ↦ ⟪grad t x, v⟫`; the regularity predicates
(`IsStrongClass`, `IsMaxRegClass`) state the conditions these fields satisfy.

## Sources

- M. Fornoni, *Maximal regularity and optimal control for a non-local Cahn–Hilliard tumour growth model*, J. Differential Equations 410 (2024), 382–448, arXiv:2402.04204, Sections 3 and 4 (the derivatives `∂ₜφ`, `∇φ`, `∇²φ` of maximal and strong solutions).
