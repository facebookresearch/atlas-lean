# Contact-rate regulation in the adaptive-contact-rate SIR model

Let `cs, γ, α, u > 0`, let `g : ℝ → ℝ` be `C¹` and strictly increasing on `ℝ`, and let `h : ℝ → ℝ`
be `C¹` and strictly decreasing on `[0, ∞)`. Consider the reduced model `I' = (cs β - γ) I`,
`β' = -α (g(β) - h(u I))` (`IsSolution`), with field `F = vectorField` on `Fin 2 → ℝ`; distances
between states `(I, β)` are maximum distances. Items 2, 4 and 5 below form the second conjunct
of the statement, under (A4), and item 3 the third.

1. (Disease-free states.) Suppose that `F` vanishes at some `(I, β)` with `I > 0`. Then at every
   `(0, βd)` where `F` vanishes, `F` has, within the half-space `I ≥ 0`, the Jacobian matrix
   `[[cs βd - γ, 0], [α u h'(0), -α g'(βd)]]` (`jacobian`, with `h'(0)` the derivative of `h`
   within `[0, ∞)`), and `cs βd - γ` is positive and is an eigenvalue of that matrix (a point of
   the spectrum of its complexification). For every `κ` with `0 < κ < cs βd - γ`, with
   `r = (cs βd - γ - κ) / cs`: every solution with `I(0) > 0` has `I(0) e^{κ T} ≤ I(T)` whenever
   it stays within `r` of `(0, βd)` on `[0, T]`, and is farther than `r` from `(0, βd)` at some
   time `t ≥ 0`; and for every `δ > 0` some solution starts within `δ` of `(0, βd)` and is
   farther than `r` from it at some time `t ≥ 0`.
2. (The endemic state.) Assume (A4): `g(γ / cs)` lies in the interior of `h '' [0, ∞)`. Let
   `I_e = h⁻¹(g(γ / cs)) / u` (`endemicInfected`, with `h⁻¹ = Function.invFunOn h (Ici 0)`).
   Then `I_e > 0`, `γ / cs > 0` and `h(u I_e) = g(γ / cs)`; a state `(I, β)` with `I > 0` is a
   zero of `F` iff it is `(I_e, γ / cs)`; through every `(I₀, β₀)` with `I₀ > 0` there is a
   solution; two solutions with the same initial state and `I(0) > 0` agree for `t ≥ 0`; a
   solution with `I(0) > 0` has `I(t) > 0` for `t ≥ 0`; `(I_e, γ / cs)` is Lyapunov stable (for
   every `ε > 0` there is `δ > 0` such that every solution starting within `δ` of it stays within
   `ε` of it for `t ≥ 0`) and attracts every solution with `I(0) > 0`; and if moreover
   `g'(γ / cs) > 0` and `h'(u I_e) < 0`, there are `δ, C, μ > 0` such that every solution starting
   within `δ` of `(I_e, γ / cs)` is within `C e^{-μ t}` times its initial distance of it at every
   `t ≥ 0`.
3. (Singular perturbation.) Let `c, T > 0` and let `S̄` solve the reduced slow equation
   `S̄' = -c β_e S̄ I_e` on `[0, T]` (derivatives within `[0, T]`), where `β_e = γ / cs` and
   `I_e` is taken at `cs = c S̄`, and suppose that for every `τ ∈ [0, T]`, `S̄(τ) > 0` and, at
   `cs = c S̄(τ)`, (A4), `g'(γ / cs) > 0` and `h'(u I_e) < 0` hold. Then for every `I₀ > 0` and
   `β₀` there are `ε₀ > 0`, `C` and `κ > 0` such that for every `ε ∈ (0, ε₀)` the full model in
   slow time (`IsFullSolution`, `S̃' = -c β S̃ I`, `ε I' = (c S̃ β - γ) I`,
   `ε β' = -α (g(β) - h(u I))`) has a solution on `[0, T]` with initial state `(S̄(0), I₀, β₀)`,
   and every such solution satisfies, for every `τ ∈ [0, T]`, `|S̃(τ) - S̄(τ)| ≤ C ε` and
   `dist ((I(τ), β(τ)), (I_e, γ / cs)) ≤ C (e^{-κ τ / ε} + ε)` at `cs = c S̄(τ)`. This is weaker
   than the source's Tikhonov statement, Proposition 2, which compares `(I, β)` with the solution
   of the reduced model on the fast time scale to within `O(ε)` on all of `[0, T]`, the initial
   layer included, with one `ε*` for all initial values.
4. (Adaptation and fold-change detection.) Under (A4), for every `u' > 0` the contact rate of
   every solution with perception parameter `u'` and `I(0) > 0` tends to `γ / cs`. For
   `u₁, u₂, q > 0`, a solution with perception parameter `q u₁` starting at
   `(h⁻¹(g(γ / cs)) / u₁, γ / cs)`, the steady state for `u₁`, and a solution with perception
   parameter `q u₂` starting at `(h⁻¹(g(γ / cs)) / u₂, γ / cs)` have the same contact rate at
   every `t ≥ 0`.
5. (Set point.) Under (A4), for every `I* > 0` the parameter `u* = h⁻¹(g(γ / cs)) / I*` is
   positive and its endemic infective level `h⁻¹(g(γ / cs)) / u*` is `I*`.

## Sources

- Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2. The model is (6) of Section III.A. Item 1 is Proposition 1 (Section III.A), stated as exponential instability of the disease-free state, which its proof derives from the eigenvalue `cs βd - γ > 0` of the Jacobian. Item 2 is Theorem 1 (Section III.B), which states uniqueness, global asymptotic stability and local exponential stability under (A1)–(A4) alone; the positivity of `I` is part of the source's statement in Section III.A that (6) is positive, i.e., that the orthant is forward invariant, whose part about `β` is false: a solution with `I(0) > 0` and `β(0) ≥ 0` can reach `β < 0`. Item 3 is a weaker form of Proposition 2 (Section III.C), for the slow-time model (8) and the reduced slow equation (9), which the source derives from Khalil, Nonlinear Systems, 3rd ed., Theorem 11.1, and its Theorem 1; see `tikhonov_approximation` for what Proposition 2 states beyond item 3. The derivative conditions in item 3 are not stated in the source. Item 4 is Sections IV.A.1 and IV.A.3 and Theorem 2 of Section IV.B, with its definition of fold-change detection. Item 5 is Proposition 3 (Section IV.C). The escape bounds of item 1, the existence and uniqueness of solutions in item 2 and the existence of solutions in item 3 are standard; not stated in the cited source.
