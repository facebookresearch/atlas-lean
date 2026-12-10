# Solution of the age-structured SIR model with age-targeted vaccination

`(S, I, R)`
solves the nonlocal age-structured SIR model on `[0, T] × [0, ∞)` with rates `m`, inflows
`S_b, I_b, R_b` at age `0`, initial profiles `S₀, I₀, R₀`, and the age-targeted vaccination policy
at the ages `ages` with control `η` (Colombo and Garavello 2019, (1.1), (1.2) and (2.1)):

* `S, I, R ∈ C⁰([0, T]; L¹([0, ∞)))`: for `t ∈ [0, T]` the sections `S(t, ·), I(t, ·), R(t, ·)`
  are in `L¹([0, ∞))`, and `‖S(t') - S(t)‖_{L¹} + ‖I(t') - I(t)‖_{L¹} + ‖R(t') - R(t)‖_{L¹} → 0`
  as `t' → t` in `[0, T]`;
* there are strip functions `Ss k, Is k, Rs k` (`k = 0, …, N`) such that, with `c_k` the left end
  of strip `k` (`stripStart ages k`), `Φ(t, a) = ∫_0^∞ λ(a, a') I(t, a') da'` the force of infection
  of the whole density `I`, and the rates and `Φ` shifted in age by `c_k`, the triple
  `(Ss k, Is k, Rs k)` solves along characteristics on `[0, T] × [0, ∞)` the equations
  `∂ₜ Ss k + ∂ₓ Ss k = -d_S Ss k - Φ Ss k`, `∂ₜ Is k + ∂ₓ Is k = -d_I Is k + Φ Ss k - r_I Is k`,
  `∂ₜ Rs k + ∂ₓ Rs k = -d_R Rs k + r_I Is k`, with initial profiles `x ↦ (S₀, I₀, R₀)(c_k + x)`;
* the inflow of strip `0` is `(S_b, I_b, R_b)`, and that of strip `j + 1` at time `t` is
  `((1 - η_j(t)) Sⱼ, Iⱼ, Rⱼ + η_j(t) Sⱼ)`, where `(Sⱼ, Iⱼ, Rⱼ)` is the value of the strip functions
  of strip `j` at time `t` and relative age `ages j - c_j`, the vaccination age `ages j`;
* `(S, I, R)(t, a) = (Ss k, Is k, Rs k)(t, a - c_k)` for `t ∈ [0, T]` and `a` in strip `k`:
  `a ≥ c_k` and `a < ages j` for every `j ≥ k`.
