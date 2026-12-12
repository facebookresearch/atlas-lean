# Tri Law revenue Curve

For `v > 0`, `0 < q < 1` and `0 ≤ x ≤ 1`, the extended revenue curve of `Tri(v, q)` at `x` is
`min (v * x) (v * q * (1 - x) / (1 - q))`. At positive quantiles this follows from
`SingleItemPricing.revenueCurve_triLaw`; at zero it follows from the high-price limit.
