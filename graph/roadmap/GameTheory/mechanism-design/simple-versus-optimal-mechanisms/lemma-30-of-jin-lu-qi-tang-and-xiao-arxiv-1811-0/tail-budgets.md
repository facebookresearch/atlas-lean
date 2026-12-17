# Tail budgets

For a finite set `t`, curves `rr i` (`i ∈ t`) concave and continuous on `[0, 1]` with `rr i
0 ≥ 0`, `rr i 1 ≥ 0`, `p > 0`, `sellQuantile (rr i) p < 1`, and `∑ i ∈ t, buyerPot (rr i) p ≤
B`, each `virtualCDF (rr i)` is `[0, 1]`-valued and monotone, `1 - virtualCDF (rr i)` is
integrable on `(p, ∞)` with integral at most `tailBudget (rr i) p`, `0 ≤ tailBudget (rr i) p`,
and `∑ i ∈ t, Real.log (1 + tailBudget (rr i) p) ≤ B`.
