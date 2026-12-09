# Buyer Pot diminish Curve Ioc

For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < U`, `lam > 0`, `D ≥ 0`,
`exp (-D) * lam - (1 - exp (-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, `odds r p =
p / lam` on `(0, v]`, `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, `sellQuantile
r v < 1`, and `D ≤ buyerPot r q` for all `q ∈ [v, U)`, every `p ∈ (0, U]` satisfies `buyerPot
(diminishCurve r D U) p = buyerPot r p - D`.
