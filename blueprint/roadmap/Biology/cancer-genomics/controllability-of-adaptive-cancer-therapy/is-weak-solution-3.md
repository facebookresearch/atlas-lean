# Weak solution of the tumor-density equation

A pair `(y, g)` is a weak solution of
`y_t - ∇ · (k ∇y) = c(t) y` in `Q = (0, T) × Ω`, `y = 0` on `∂Ω`, `y(·, 0) = y₀`, when it is in the
Dirichlet energy class (`IsDirichletEnergy`, `g` the spatial gradient of `y`) and for every smooth
test function `φ` with compact support in `(-∞, T) × Ω`
`∫_Q (-y ∂ₜφ + k ⟨g, ∇ₓφ⟩ - c(t) y φ) dx dt = ∫_Ω y₀(x) φ(0, x) dx`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), equations (1) and (3), https://doi.org/10.48550/arXiv.2407.08345.
