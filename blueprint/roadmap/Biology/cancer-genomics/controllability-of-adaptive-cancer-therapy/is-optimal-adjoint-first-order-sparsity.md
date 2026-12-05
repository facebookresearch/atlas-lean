# Sparsity of optimal drug schedules in an elastic phase-field tumour model

Let `P` satisfy
the hypotheses (A1)–(A8) together with the domain hypotheses and the control bounds
(`P.Assumptions`), and let the admissible control `w` with weak solution `X` be optimal
(`P.IsOptimal w X`). Then:

* the adjoint system for `w` and `X` has a weak solution (`P.IsAdjoint w X Y`), and any two weak
  solutions `Y`, `Y'` have `p`, `q`, `r` and every component `s i` equal almost everywhere on
  `Q = (0, T) × Ω`;
* for every weak solution `Y` of the adjoint system, `w`, `X` and `Y` satisfy the first-order
  optimality system (`P.FirstOrderConditions w X Y`);
* if `γ₂ > 0` and `γ₄ > 0`, then for almost every `t ∈ (0, T)`, `w₂(t) = 0` exactly when
  `∫_Ω k(φ(t, x)) p(t, x) dx ≤ γ₄`;
* if `γ₃ > 0` and `γ₅ > 0`, then for almost every `t ∈ (0, T)`, `w₃(t) = 0` exactly when
  `∫_Ω h(φ(t, x)) r(t, x) dx ≥ -γ₅`.

## Sources

- H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorems 3, 6 and 7, (4.1)–(4.2), (4.15)–(4.16) and (5.3)–(5.4).
