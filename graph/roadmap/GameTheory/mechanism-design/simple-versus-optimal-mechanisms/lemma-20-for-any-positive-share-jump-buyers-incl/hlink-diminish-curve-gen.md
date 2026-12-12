# Hlink diminish Curve gen

For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < U`, `lam > 0`, `exp
(-D) * lam - (1 - exp (-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, `odds r p = p /
lam` on `(0, v]`, `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, `D ≥ 0`,
`sellQuantile r v < 1`, and `buyerPot r` antitone on `[v, U]`, every `p ∈ [v, U]` satisfies `1 -
p * (1 - sellQuantile r p) / (p * exp (-D) + (p - 1) * (1 - sellQuantile r p) * (1 - exp (-D)))
≤ sellQuantile (diminishCurve r D U) p`.
