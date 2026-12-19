# Bolus concentration in the one-compartment model

For doses `d i` given at times `t i`,
a clearance rate `lam` and a dose-to-concentration factor `σ`, the value at time `s` of
`∑ i, if t i ≤ s then amount lam 0 (σ * d i) (s - t i) else 0`: the sum, over the doses with
`t i ≤ s`, of the one-compartment amount `amount lam 0 (σ * d i)` (rate `lam`, no infusion,
initial amount `σ * d i`) at the time `s - t i` elapsed since the dose.

## Sources

- Fernández, Pola and Sáinz-Pardo, Math. Model. Nat. Phenom. 17 (2022), 12; arXiv:2110.07250, (6) and Proposition 1, formula (12).
