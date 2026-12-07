# Reduction to half-integral characteristics

Let `τ ∈ 𝔖_g` and let `r > 0` be even.
There are `a, b ∈ ℤ^g`, with all entries in `[0, r)`, such that
`det(Im τ)^{1/2} |θ_{(m₁, m₂)}(τ, 0)|² ≤ ‖θ‖(τ, (1/r)(τa + b))²` for all `2^{2g}`
characteristics `m₁, m₂ ∈ {0, 1/2}^g`. This is the inequality
`max_{e ∈ Z_r(τ)} ‖θ‖²(τ, e) ≥ (det Im τ)^{1/2} F(τ)²`, with
`F(τ) = max_{(m₁, m₂) ∈ {0, 1/2}^{2g}} |θ_{(m₁, m₂)}(τ, 0)|`, in the form: a single point
`e = (1/r)(τa + b)` has `‖θ‖²(τ, e) ≥ (det Im τ)^{1/2} |θ_{(m₁, m₂)}(τ, 0)|²` for every
half-integral characteristic. Here `Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`, on which
`‖θ‖(τ, ·)` is well defined by `Siegel.thetaNorm_add_lattice`; the points `(1/r)(τa + b)` with
the entries of `a, b` in `[0, r)` represent its classes.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, p. 19, where the maximum is printed over `(m₁, m₁)`.
