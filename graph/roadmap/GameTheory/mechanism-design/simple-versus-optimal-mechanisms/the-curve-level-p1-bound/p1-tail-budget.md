# P1 Tail Budget

`P1TailBudget t r p C` asserts the existence of `A : ℕ → ℝ` with `∫ x in Ioi p, (1 -
virtualCDF (r i) x) ≤ A i` and `0 ≤ A i` for all `i ∈ t`, and `∑ i ∈ t, Real.log (1 + A i) ≤ C`.
