# Simple versus optimal mechanisms

Given iteration parameters `1 < vs ≤ U ≤ γs`, `1 < γ' < γ ≤ γs`, `R γ' = R γ + D`, `0 ≤ D ≤
Ds = (vs - 1) / (3 * γs^2) * κ * δs`, `0 < δs ≤ 1 / 2`, `0 < κ ≤ 1`, slack `R γ + log (1 + U *
sellQuantile r U / (1 - sellQuantile r U)) ≤ R U - δs`, other buyers `ρ i` with `virtualCDF (ρ
i) 1 = 1 - qo i` and `qo i ≤ qs i ≤ 1` for `i ∈ s` and `κ ≤ ∏ i ∈ s, (1 - qs i)`, old buyer `r`
concave and continuous on `[0, 1]` with `r(0) = 0`, maximized at `sellQuantile r U`, `1 ≤
rightSlope r u` for `u ∈ (0, sellQuantile r U)`, `rightSlope r ≤ γ` on `(0, 1)`, `1 < U ≤ γ`,
`lam > 0`, `exp (-D) * lam - (1 - exp (-D)) > 0`, `odds r p = p / lam` on `(0, U]`, support-top
data `(u', φu, Fu)` with `1 < u' ≤ γ'`, `1 ≤ φu ≤ u'`, `0 < Fu ≤ 1`, `pricingPotential (fun _ =>
Fu) u' ≤ D`, `∫ x in φu..γ, (1 - virtualCDF r x) ≤ (u' - φu) * (1 - Fu)`, and for every `y ∈ [1,
φu)` witnesses `p, φ', Fp, Fp'` satisfying `vs ≤ p ≤ γ'`, `y ≤ φ' ≤ γ`, `0 < Fp ≤ 1`, `Fp' = p *
Fp / (p * exp (-D) + (p - 1) * Fp * (1 - exp (-D)))`, `(γ - y) - (p - y) * (1 - Fp) ≤ ∫ x in
y..γ, virtualCDF r x`, `virtualCDF (diminishCurve r D U) x ≤ Fp'` on `(y, φ')`, `∫ x in φ'..γ,
virtualCDF (diminishCurve r D U) x ≤ (γ - φ') - (p - φ') * (1 - Fp')`, and `R γ + log (1 + p *
(1 - Fp) / Fp) ≤ R p - δs`, proves `∫ x in γ'..γ, (exp (-Q x) - exp (-Q γ')) ≤ ∫ x in 1..γ, (∏ i
∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF (diminishCurve r D U) x *
exp (-Q γ'))`.
