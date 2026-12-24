# Shares exist

For a finite active set `s` with `BuyerState (rr i) (lam i) (vv i) u` (`i ∈ s`), `k ∈ s`
with `0 < buyerPot (rr k) (vv k)` (maximality of `vv k` is not required), `0 < Ds`, and `D = min Ds
(∑ i ∈ s, buyerPotC (rr i) (vv i) (vv k))`, there exist `ub ∈ [vv k, u]` and shares `d : ℕ → ℝ`
with `0 ≤ d i`, `Function.rightLim (buyerPotC (rr i) (vv i)) ub ≤ d i ≤ Function.leftLim
(buyerPotC (rr i) (vv i)) ub`, `∑ i ∈ s, d i = D`, `d i ≤ buyerPotC (rr i) (vv i) q` (`q < ub`),
and `buyerPotC (rr i) (vv i) p ≤ d i` (`p > ub`).
