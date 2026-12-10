# Lemma20 E1 nonjump

Given iteration parameters `1 < vs ≤ v ≤ γs`, `1 < γ' < γ ≤ γs`, `R γ' = R γ + D`, `0 < D ≤
Ds = (vs - 1) / (3 * γs^2) * κ * δs`, `0 < δs ≤ 1 / 2`, `0 < κ ≤ 1`, other buyers `ρ i` with
`virtualCDF (ρ i) 1 = 1 - qo i` and `qo i ≤ qs i ≤ 1` for `i ∈ s` and `κ ≤ ∏ i ∈ s, (1 - qs i)`,
old buyer `r` concave and continuous on `[0, 1]` with `r(0) = 0`, price cap `r(x) ≤ Uo * x`,
maximizer `sellQuantile r v`, `1 ≤ rightSlope r u` for `u ∈ (0, sellQuantile r v)`, `rightSlope
r ≤ γ` on `(0, 1)`, `(valueLaw r).real (Iio p) < 1` for `p ∈ (0, Uo)`, `lam > 0`, `odds r p = p
/ lam` on `(0, v]`, `p / (1 + odds r p) < v / (1 + v / lam)` for `p ∈ (v, Uo)`, `v < ub`, `ub ≤
γ`, `Uo ≤ γ'`, selection `D ≤ buyerPotC r v q` for `q < ub` and `buyerPotC r v p ≤ D` for `p >
ub` (with `D = buyerPotC r v ub`), and slack `R γ + log (1 + p * sellQuantile r p / (1 -
sellQuantile r p)) ≤ R p - δs` for `p ∈ [v, Uo]`, concludes `∫ x in γ'..γ, (exp (-Q x) - exp (-Q
γ')) ≤ ∫ x in 1..γ, (∏ i ∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF
(diminishCurve r D ub) x * exp (-Q γ'))`.
