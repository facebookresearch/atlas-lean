# Solution of the age-structured SIR model with time-targeted vaccination

`(S, I, R)`
solves the nonlocal age-structured SIR model on `[0, T] × [0, ∞)` with rates `m`, inflows
`S_b, I_b, R_b` at age `0`, initial profiles `S₀, I₀, R₀`, and the time-targeted vaccination
policy at the campaign times `times` with control `ν` (Colombo and Garavello 2019, (1.1), (1.5)
and (2.1)):
there are slab functions `Ss k, Is k, Rs k` (`k = 0, …, N`) such that, with `d_k` and `e_k` the
start and the end of slab `k` (`slabStart times k`, `slabEnd T times k`) and `D_k = e_k - d_k`,

* `Ss k, Is k, Rs k ∈ C⁰([0, D_k]; L¹([0, ∞)))`: for `t ∈ [0, D_k]` their sections are in
  `L¹([0, ∞))`, and the sum of the `L¹` distances of the three sections at `t'` and at `t` tends
  to `0` as `t' → t` in `[0, D_k]`;
* with the rates shifted in time by `d_k` and `Φ_k(t, a) = ∫_0^∞ λ(a, a') Is k (t, a') da'`, the
  triple `(Ss k, Is k, Rs k)` solves along characteristics on `[0, D_k] × [0, ∞)` the equations
  `∂ₜ Ss k + ∂ₐ Ss k = -d_S Ss k - Φ_k Ss k`, `∂ₜ Is k + ∂ₐ Is k = -d_I Is k + Φ_k Ss k - r_I Is k`,
  `∂ₜ Rs k + ∂ₐ Rs k = -d_R Rs k + r_I Is k`, with inflows `t ↦ (S_b, I_b, R_b)(d_k + t)` at
  age `0`;
* the initial profiles of slab `0` are `(S₀, I₀, R₀)`, and those of slab `j + 1` at age `a` are
  `((1 - ν_j(a)) Sⱼ, Iⱼ, Rⱼ + ν_j(a) Sⱼ)`, where `(Sⱼ, Iⱼ, Rⱼ)` is the value of the slab functions
  of slab `j` at its final time `D_j` and age `a`;
* `(S, I, R)(t, a) = (Ss k, Is k, Rs k)(t - d_k, a)` for `a ≥ 0` and `t` in slab `k`: `d_k ≤ t ≤ T`
  and `t < times j` for every `j ≥ k`.
