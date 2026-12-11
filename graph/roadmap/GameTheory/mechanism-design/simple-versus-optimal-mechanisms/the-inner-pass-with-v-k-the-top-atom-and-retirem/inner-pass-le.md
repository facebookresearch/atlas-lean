# Inner Pass le

Let `1 < vs`, `0 < δs ≤ 1/2`, `0 < κ ≤ 1` and `Ds = (vs - 1) / (3 * γs^2) * κ * δs`. Let `1
< γ k` for `k ≤ n` and `γ 0 ≤ γs`. For `k < n` let `R (γ (k + 1)) = R (γ k) + d k` and `0 ≤ d k
≤ Ds`, and, when `0 < d k`, `d k ≤ buyerPotC (rr k) (vv k) q` for `q < ub` and `buyerPotC (rr k)
(vv k) p ≤ d k` for `p > ub`. Let `R (γ 0) + ∑ i ∈ Finset.range n, buyerPot (rr i) p ≤ R p - δs`
for `p ∈ (1, ub]`. For `k < n` let `rr k` be concave and continuous on `[0, 1]` with `rr k 0 =
0` and maximized at `sellQuantile (rr k) (vv k)`, with `1 ≤ rightSlope (rr k) u` on `(0,
sellQuantile (rr k) (vv k))` and `rightSlope (rr k) u ≤ γ k` on `(0, 1)`. Let `1 < vv k`, `vs ≤
vv k ≤ γs`, `vv k ≤ ub` and `0 < lam k`, with `(valueLaw (rr k)).real (Iio p) < 1` on `(0, ub)`,
`odds (rr k) p = p / lam k` on `(0, vv k]`, and `p / (1 + odds (rr k) p) < vv k / (1 + vv k /
lam k)` on `(vv k, ub)`. For `i < n` let `virtualCDF (rr i) 1 = 1 - qold i` and `virtualCDF
(innerCurveEq rr vv d ub i) 1 = 1 - qnew i`, with `qold i ≤ qs i`, `qnew i ≤ qs i` and `0 ≤ qs i
≤ 1`, and let `κ ≤ ∏ i ∈ Finset.range n, (1 - qs i)`. Then for every `k < n`, `∫ x in γ (k +
1)..γ k, (exp (-Q x) - exp (-Q (γ (k + 1)))) ≤ ∫ x in 1..γ k, (∏ i ∈ (Finset.range n).erase k,
virtualCDF (hybridCurveEq rr vv d ub k i) x) * (virtualCDF (rr k) x * exp (-Q (γ k)) -
virtualCDF (innerCurveEq rr vv d ub k) x * exp (-Q (γ (k + 1))))`.
