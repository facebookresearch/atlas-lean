# Lemma21 lower data gen

For concave continuous `r, rb` on `[0, 1]` with `r(0) = rb(0) = 0`, `r` maximized at
`sellQuantile r v ∈ (0, 1)` with `r (sellQuantile r v) = v * sellQuantile r v`, `vs ≤ v`, `P ≤
γ' < γ`, `rightSlope rb ≤ γ` on `(0, 1)`, every `y ∈ [1, Y0)` having `0 < virtualQuantile r y`
and `r (virtualQuantile r y) / virtualQuantile r y ≤ P`, and for every `p ∈ [v, P]` both `1 - p
* (1 - sellQuantile r p) / (p * exp (-D) + (p - 1) * (1 - sellQuantile r p) * (1 - exp (-D))) ≤
sellQuantile rb p` and `R γ + log (1 + p * sellQuantile r p / (1 - sellQuantile r p)) ≤ R p -
δs`, produces for every `y ∈ [1, Y0)` witnesses `p, φ', Fp, Fp'` satisfying `vs ≤ p ≤ γ'`, `y ≤
φ' ≤ γ`, `0 < Fp ≤ 1`, `Fp' = p * Fp / (p * exp (-D) + (p - 1) * Fp * (1 - exp (-D)))`, `(γ - y)
- (p - y) * (1 - Fp) ≤ ∫ x in y..γ, virtualCDF r x`, `virtualCDF rb x ≤ Fp'` on `(y, φ')`, `∫ x
in φ'..γ, virtualCDF rb x ≤ (γ - φ') - (p - φ') * (1 - Fp')`, and `R γ + log (1 + p * (1 - Fp) /
Fp) ≤ R p - δs`.
