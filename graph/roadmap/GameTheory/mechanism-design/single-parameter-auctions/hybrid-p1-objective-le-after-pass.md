# Full-pass hybrid objective monotonicity

For stages `0, …, n` with `1 < γ k`, `γ (k + 1)
≤ γ k`, every curve `r k i` concave and continuous on `[0, 1]`, only buyer `k` changing at step
`k : Fin n`, `virtualCDF (r k k) x = virtualCDF (r (k + 1) k) x` for all `x > γ k`, and
inequality (E1) holding at each step `k : Fin n`, the hybrid objective does not decrease over
the pass: `hybridP1Objective Finset.univ (r 0) (γ 0) ≤ hybridP1Objective Finset.univ (r n) (γ
n)`.
