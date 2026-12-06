# Argument of the logarithm in the cumulative Emax effect of bolus doses

For a clearance
rate `lam`, a constant `k`, a final time `T`, dose times `t` and doses `d`, the quotient
`(∏ i, (∑ j < i, d j * exp (lam * (t j - t i)) + d i + k)) /`
`∏ i, (∑ j ≤ i, d j * exp (lam * (t j - Fin.snoc t T i.succ)) + k)`, that is
`∏_{i=1}^N (∑_{j<i} d_j e^{λ(t_j - t_i)} + d_i + k) /`
`∏_{i=1}^N (∑_{j≤i} d_j e^{λ(t_j - t_{i+1})} + k)` with `t_{N+1} = T`. The factor `i = 1` of the
numerator is `d_1 + k`, and `x / 0 = 0`.

## Sources

- Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12; arXiv:2110.07250, Lemma 1, formula (13).
