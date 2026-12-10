# Outer step curves

For a finite set `s`, `k ∈ s`, curves `rr i`, reals `vv i, lam i, d i, ub, D, Ds, γ, γ'`:
assume for every `i ∈ s` that `rr i` is concave and continuous on `[0, 1]` with `rr i 0 = 0`, `1
< vv i ≤ ub`, `0 < lam i`, `(valueLaw (rr i)).real (Iio p) < 1` on `(0, ub)`, `odds (rr i) p = p
/ lam i` on `(0, vv i]`, `p / (1 + odds (rr i) p) < vv i / (1 + vv i / lam i)` for `p ∈ (vv i,
ub)`, `0 < buyerPot (rr i) (vv i)`, `vv i ≤ vv k`, and `0 ≤ d i`; assume `0 < Ds`, `D = min Ds
(∑ i ∈ s, buyerPot (rr i) (vv k))`, `∑ i ∈ s, d i = D`, `d i ≤ buyerPotC (rr i) (vv i) q` for `q
< ub` when `0 < d i`, and `R γ' = R γ + D`. Writing `rb i = innerCurveEq rr vv d ub i` and `s' =
s.filter (fun i => 0 < buyerPot (rb i) (vv i))`: `0 < D`, `∑ i ∈ s', buyerPot (rb i) (vv i) = ∑
i ∈ s, buyerPot (rr i) (vv i) - D`, `s'.card ≤ s.card`, either `D = Ds` or (`D < Ds`, `D = ∑ i ∈
s, buyerPot (rr i) (vv k)`, `buyerPot (rb k) (vv k) = 0`, and `s'.card < s.card`), `rb i = fun _
=> 0` for every `i ∈ s` with `¬ 0 < buyerPot (rb i) (vv i)`, and `R γ' + ∑ i ∈ s', buyerPot (rb
i) p = R γ + ∑ i ∈ s, buyerPot (rr i) p` for all `p ∈ (0, ub]`.
