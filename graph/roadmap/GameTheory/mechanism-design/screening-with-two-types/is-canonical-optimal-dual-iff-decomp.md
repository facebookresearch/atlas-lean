# Complete parametric decomposition (canonical `FiniteSynthesisLP` two-value buyer LP)

A real vector is an optimal dual of the canonical 20-row LP if and only if it has the displayed
form for some
* `s ∈ [1 / 4, 1 / 2]` on `IC(H→L)`,
* nonnegative paired normalization shifts `tL, tH ≥ 0` on `(N⁺(L), N⁻(L))` and `(N⁺(H), N⁻(H))`,
* weight function `z : Row T1 (Fin 2) → ℝ`, nonnegative on the 12 inactive zero rows (diagonal
  DSIC, always-allowed forbidden, disabled BIC, disabled interim IR).

The vector determines `s`, `tL`, `tH` and the twelve inactive values of `z`, which are its own
coordinates on those rows. The values of `z` on the eight active rows are not used, so the witness
`z` itself is not unique.
