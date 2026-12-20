# Nonstandard discrete-time SIR scheme

The sequences `x`, `y`, `z : ℕ → ℝ` (susceptible,
infected and removed individuals at steps `n = 0, 1, 2, …`) satisfy, at every step `n`, the
Mickens-type nonstandard finite difference scheme for the SIR model with standard incidence, with
transmission rate `b`, removal rate `c` and step size `h`:
`(x (n + 1) - x n) / h = -(b x (n + 1) y n / (x n + y n))`,
`(y (n + 1) - y n) / h = b x (n + 1) y n / (x n + y n) - c y (n + 1)` and
`(z (n + 1) - z n) / h = c y (n + 1)`.
Divisions follow Lean's convention `a / 0 = 0`.

## Sources

- M. Lemos-Silva, S. Vaz and D. F. M. Torres (2025), Section 3, system (5).
