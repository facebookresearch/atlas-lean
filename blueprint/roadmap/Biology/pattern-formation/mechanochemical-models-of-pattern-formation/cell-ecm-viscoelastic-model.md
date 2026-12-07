# Viscoelastic cell–ECM model on a circle: closed equation and periodicity

On `x ∈ [ell, L]` and `t ∈ [0, T]` with `T > 0`, `n` and `ρ` are the normalized cell and ECM
densities and `u` is the displacement of the cell–ECM continuum. The generic four-parameter linear
viscoelastic law `L_a[σ] = L_b[ε]` with nonnegative coefficients contains the linear elastic,
viscous, Kelvin–Voigt, Maxwell, standard-linear-solid and Jeffrey laws; the source requires a
positive elastic modulus and viscosity (`E > 0`, `η > 0`), so each specialization assumes strict
positivity of its moduli and viscosities. Cells diffuse with motility `D > 0`, move up ECM gradients
with haptotactic sensitivity `α > 0`, are advected with the continuum velocity `∂_t u`, and grow
logistically with rate `r > 0`; the ECM is advected. At low Reynolds number the force balance
`∂_x (σ_c + σ_m) + ρ F = 0` holds with cell traction stress `σ_c` (traction parameter `τ > 0`,
`λ ≥ 0`), tethering force `F = -s u` (`s > 0`) and matrix stress `σ_m` satisfying
`L_a[σ_m] = L_b[∂_x u]`; applying `L_a` to the force balance gives the closed equation
`L_b[∂_{xx} u] = L_a[s ρ u - ∂_x σ_c]`. The fields are smooth on an open neighbourhood `U` of
`[0, T] × ℝ` and periodic in `x` with period `L - ell` for `t ∈ [0, T]`, i.e. the problem is posed
on a circle of length `L - ell`, so all `x`-derivatives, both fluxes and the total stress are
periodic. The matrix stress is recorded as periodic in `x` as part of that circle formulation. Mere
endpoint equalities for `n`, `∂_x n`, `ρ`, `∂_{xx} ρ`, `u`, `∂_x u` do not imply periodic fluxes, as
the fields `n = 1`, `u = 0`, `ρ = 1 + x (1 - x)` on `[0, 1]` show, correcting the printed boundary
conditions (17).

## Sources

- C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, "Mechanical models of pattern and form in biological tissues: the role of stress–strain constitutive equations", Bulletin of Mathematical Biology 83 (2021), https://doi.org/10.1007/s11538-021-00912-5, Section 2.2, equations (1)–(9) and Table 1; Section 3, equations (10)–(17); the model follows Murray, Oster and coworkers.
