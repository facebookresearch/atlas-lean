# Weak solution of the backward adjoint equation

A pair `(p, h)` is a weak solution of
`-p_t - ∇ · (k ∇p) - c(t) p = f` in `Q = (0, T) × Ω`, `p = 0` on `∂Ω`, `p(·, T) = 0`, when it is in
the Dirichlet energy class (`IsDirichletEnergy`, `h` the spatial gradient of `p`) and for every
smooth test function `φ` with compact support in `(0, ∞) × Ω`
`∫_Q (p ∂ₜφ + k ⟨h, ∇ₓφ⟩ - c(t) p φ - f φ) dx dt = 0`.
The test functions may be nonzero at `t = T`.

## Sources

- A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 4, equation (9), https://doi.org/10.48550/arXiv.2407.08345.
