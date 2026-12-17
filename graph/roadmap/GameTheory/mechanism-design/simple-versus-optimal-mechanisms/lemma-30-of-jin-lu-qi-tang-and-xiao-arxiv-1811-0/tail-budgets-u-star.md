# Tail budgets u Star

For `ε > 0`, a finite set `t`, curves `rr i` (`i ∈ t`) concave and continuous on `[0, 1]`
with `rr i 0 ≥ 0`, `rr i 1 ≥ 0`, `sellQuantile (rr i) (Rinv ε) < 1`, and `∑ i ∈ t, buyerPot (rr
i) x ≤ R x` for `x > 1`, each `1 - virtualCDF (rr i)` is integrable on `(Rinv ε, ∞)` with
integral at most `tailBudget (rr i) (Rinv ε)`, `0 ≤ tailBudget (rr i) (Rinv ε)`, and `∑ i ∈ t,
Real.log (1 + tailBudget (rr i) (Rinv ε)) ≤ ε`.
