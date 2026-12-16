# Solutions, bolus decay and infusion rates of the three-compartment effect-site model

Let the volumes and clearances `V₁, V₂, V₃, Q₂, Q₃, CL` (`Params`) and the equilibration rate `k_e0`
be positive. For a solution `(A₁, A₂, A₃)` of the amount equations with input `u` (`IsSolution`),
write `C_p = A₁ / V₁` for the plasma concentration and `C_e = effectConc k_e0 C_e0 C_p` for the
effect-site concentration that starts at `C_e0`; `M` is the rate matrix (`rateMatrix`),
`e₁ = Pi.single 0 1`, and derivatives are taken within `t ≥ 0`. Then:

1. `(A₁, A₂, A₃)` solves the amount equations exactly when `A = ![A₁, A₂, A₃]` solves
    `A' = M A + u e₁` at every `t ≥ 0`; the off-diagonal entries of `M` are nonnegative and its
    columns sum to `-CL / V₁`, `0` and `0`. For every input `u` continuous on `t ≥ 0` and all
    initial amounts there is a solution, and two solutions with the same input and the same
    initial amounts agree for `t ≥ 0`. Every solution has `(A₁ + A₂ + A₃)' = u - CL C₁` at every
    `t ≥ 0`. If `u` is nonnegative on `t ≥ 0` and the initial amounts are nonnegative, then
    `A₁, A₂, A₃ ≥ 0` for `t ≥ 0`, and for `C_e0 ≥ 0` also `C_e ≥ 0` there and, for `EC50 > 0`,
    `γ > 0` and `Emax ≥ 0`, the drug effect `response E0 Emax EC50 γ (C_e t)` lies between `E0`
    and `E0 + Emax`.
2. For every solution and every `C_e0`, `C_e` starts at `C_e0` and solves
    `C_e' = k_e0 (C_p - C_e)` at every `t ≥ 0`, and every function that starts at `C_e0` and
    solves this equation at every `t ≥ 0` equals `C_e` for `t ≥ 0`. For every function `C_p`
    and every `t`, `effectConc k_e0 0 C_p t = ∫ s in 0..t, k_e0 * exp (-k_e0 * (t - s)) * C_p s`.
3. There are `λ₁ > λ₂ > λ₃ > 0` and `w₁, w₂, w₃ ≥ 0` with `w₁ + w₂ + w₃ = 1` such that the
    characteristic polynomial of `M` is `(X + λ₁) (X + λ₂) (X + λ₃)`, the real spectrum of `M`
    is `{-λ₁, -λ₂, -λ₃}`, and every solution with `u = 0` and initial amounts `(D, 0, 0)` (a
    bolus `D`) has `C_p(t) = c₁ e^{-λ₁ t} + c₂ e^{-λ₂ t} + c₃ e^{-λ₃ t}` with
    `cⱼ = (D / V₁) wⱼ` for `t ≥ 0`. With the peripheral exit rates `k₂₁ = Q₂ / V₂` and
    `k₃₁ = Q₃ / V₃`, `λ₃ < min k₂₁ k₃₁ ≤ λ₂ ≤ max k₂₁ k₃₁ < λ₁`; if `k₂₁ ≠ k₃₁`, the middle
    inequalities are strict and `w₁, w₂, w₃ > 0`, and if `k₂₁ = k₃₁`, then `λ₂ = k₂₁` and
    `w₂ = 0`.
4. For a constant plasma concentration `c` (the function `fun _ ↦ c`) and every `C_e0` and `t`,
    `C_e(t) = c + (C_e0 - c) e^{-k_e0 t}` and `c - C_e(t + log 2 / k_e0) = (c - C_e(t)) / 2`:
    the gap to equilibrium halves over each equilibration half-time `log 2 / k_e0`. For
    half-times `0 < τ < τ'`, a constant plasma concentration `c > 0` and `t > 0`, the
    effect-site concentration with rate `log 2 / τ'` from `0` is below the one with rate
    `log 2 / τ` from `0`; in particular, for the half-times `10`, `5` and `5 / 2`, the
    effect-site concentrations with rates `log 2 / 10`, `log 2 / 5` and `log 2 / (5 / 2)`
    increase in this order.
5. Let a plasma target `c` have derivative `c'` at every `t ≥ 0`, with `c'` continuous on
    `t ≥ 0`, and let `a₂`, `a₃` be peripheral amounts. Then `tciRate p c c' a₂ a₃` is
    continuous on `t ≥ 0`; with it as input, a solution from the initial amounts
    `(V₁ c(0), a₂, a₃)` exists and every such solution has `C_p = c` for `t ≥ 0`; every input
    `u` with a solution from initial peripheral amounts `a₂`, `a₃` that has `C_p = c` for
    `t ≥ 0` equals `tciRate p c c' a₂ a₃` for `t ≥ 0`; and an input that is continuous and
    nonnegative on `t ≥ 0`, with such a solution, exists exactly when `tciRate p c c' a₂ a₃` is
    nonnegative on `t ≥ 0`. Likewise, let an effect-site target `e` have derivative `e'`, and
    `e'` derivative `e''`, at every `t ≥ 0`, with `e''` continuous on `t ≥ 0`, and let
    `u_e = tciRate p (e + e' / k_e0) (e' + e'' / k_e0) a₂ a₃`. With input `u_e`, a solution
    from the initial amounts `(V₁ (e(0) + e'(0) / k_e0), a₂, a₃)` exists and every such
    solution has `effectConc k_e0 (e 0) C_p = e` for `t ≥ 0`; every input `u` with a solution
    from initial peripheral amounts `a₂`, `a₃` that has `effectConc k_e0 (e 0) C_p = e` for
    `t ≥ 0` equals `u_e` for `t ≥ 0`; and an input that is continuous and nonnegative on
    `t ≥ 0`, with such a solution, exists exactly when `u_e` is nonnegative on `t ≥ 0`.

## Sources

- M. M. Sahinovic, M. M. R. F. Struys and A. R. Absalom, *Clinical pharmacokinetics and pharmacodynamics of propofol*, Clin. Pharmacokinet. 57 (2018), 1539–1558: section "Compartmental Modelling" and Fig. 2 for the model and for pharmacokinetic models that compute the infusion rates achieving a target concentration in plasma or at the effect site, and section "Pharmacodynamics (PD)" for the sigmoid `E_max` model of the effect-site concentration (subsection "PD Modelling") and for the plasma–effect-site equilibration half-times of propofol (subsection "Cardiovascular System"): `2.5` minutes for the hypnotic effect, and `5` minutes in young and up to `10` minutes in elderly patients for the haemodynamic effect. The source gives the model as a diagram (Fig. 2), and these half-times and target-controlled infusion in words; the mathematics of the five items is not in it and follows from the model.
