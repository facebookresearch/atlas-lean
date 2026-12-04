# Spectral threshold for the activity-driven SIS DBMF map

Let `P` be parameters of the
activity-driven SIS epidemic on a finite type `ι` of degree classes, with `0 < δ ≤ 1`, `β > 0`,
`0 < π_{d,S} ≤ 1` and `0 < π_{d,X} ≤ 1`, fractions `m_d > 0` with `∑_d m_d = 1`, degrees
`deg d < n`, and `β n (d_avg + d_max) / (n - 1) ≤ 1`, where `d_avg = ∑_d m_d deg d`
(`avgDegree`) and `d_max` is the largest degree (`maxDegree`); divisions use the convention
`x / 0 = 0`, so for `n = 1`, where every degree is `0`, the two conditions read `0 ≤ 1` and
`δ ≤ 1`. Let `f` be the DBMF map (`dbmfMap`), `F` the threshold matrix (`thresholdMatrix`), and
`ρ(F)` the largest modulus of a complex eigenvalue of `F`
(`spectralRadius ℂ (F.map (algebraMap ℝ ℂ))`). Then `f` maps the box `[0, 1]^ι` into itself,
and:

1. if `ρ(F) ≤ 1`, then `0` is the only `x` in the box with `f x = x`; for every `ε > 0` there is
   `η > 0` such that every orbit `k ↦ f^[k] x` with `x` in the box and `‖x‖ < η` (the sup norm)
   has `‖f^[k] x‖ < ε` for all `k`; and every orbit starting in the box tends to `0`;
2. if `ρ(F) > 1`, then there is `x*` with `0 < x*_d < 1` for every class `d` such that the `x`
   in the box with `f x = x` are exactly `0` and `x*`; and if moreover
   `δ + β n (d_avg + d_max) / (n - 1) ≤ 1`, then for every `ε > 0` there is `η > 0` such that
   every `x : ι → ℝ` with `‖x - x*‖ < η` has `‖f^[k] x - x*‖ < ε` for all `k`, and every orbit
   starting in the box at a state other than `0` tends to `x*`.

## Sources

- A. R. Hota, T. Sneh and K. Gupta, arXiv:2011.00445v2, Proposition 4.4, for the DBMF approximation (4.3) of Definition 4.3 with the degrees and fractions of Section 2. The source states it under `β (d_avg + d_max) ≤ 1` and, for the stability of `x*`, under `δ + β (d_avg + d_max) ≤ 1`, for degrees in `{1, 2, …, d_max}`; its proof (Appendix A.2.2) reduces it to Theorem A.2 after bounding the row sums of `F - (1 - δ) I` with `n / (n - 1)` replaced by `1`. The factor `n / (n - 1)` in the two conditions and classes of degree `0` are not in the source, which does not define its stability notions.
