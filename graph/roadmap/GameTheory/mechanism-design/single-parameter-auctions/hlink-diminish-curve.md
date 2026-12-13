# Selling-quantile lower bound on `(v, Uo)`

Under the hypotheses of
`sellQuantile_diminishCurve` with `1 < v < U`, together with the beyond-cutoff potential bound
`pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D` on `[U, Uo]`, every `p ∈ [v, Uo]`
satisfies `1 - Fp' ≤ sellQuantile (diminishCurve r D U) p`, where `Fp'` is the closed-form
DIMINISH update at `1 - sellQuantile r p`.
