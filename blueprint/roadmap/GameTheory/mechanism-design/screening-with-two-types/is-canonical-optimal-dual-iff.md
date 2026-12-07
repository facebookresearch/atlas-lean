# Complete coordinate characterization of all real optimal duals (canonical `FiniteSynthesisLP` two-value buyer LP)

**Complete coordinate characterization of all real optimal duals (canonical `FiniteSynthesisLP`
two-value buyer LP).** A real vector `y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ` is an optimal
dual of the canonical compiled LP if and only if:
* every coordinate is nonnegative (including both negative normalization rows and all 12
  identically-zero rows: diagonal DSIC, always-allowed forbidden, disabled BIC, disabled interim
  IR),
* the paired normalization differences satisfy `U_L = 0` and `U_H = 3 / 2`,
* `s := y(IC(H→L))` lies in `[1 / 4, 1 / 2]`,
* `IR(L) = 1 / 2 + s`, `IR(H) = 1 / 2 - s`, and `IC(L→H) = 0`.
