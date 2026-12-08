# Reproduction number and threshold dynamics of the multigroup adaptive NIMFA model

(Achterberg, Sensi and Sottile 2025, Section 3). Let `ι` be a finite nonempty set of `n`
communities and `p` parameters of the model (`Params`: curing rates `δ_i > 0`; infection rates
`β_ij` forming an irreducible nonnegative matrix; link-breaking and link-creation rates
`ζ_ij, ξ_ij > 0`; awareness functions `f^br_ij`, `f^cr_ij` of `(y_i, y_j, ȳ)`, nonnegative on
`[0, 1]³`, with `ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0) > 0`). Let
`z^DFE_ij = ξ_ij f^cr_ij(0) / (ζ_ij f^br_ij(0) + ξ_ij f^cr_ij(0))`,
`F = (β_ij z^DFE_ij / δ_i)_{i,j}`, and `R₀ = ρ(M V⁻¹)` with `M_ij = β_ij z^DFE_ij` and
`V = diag(δ_i)`. Then:

1. the equilibria with zero prevalence are exactly the state `(0, z^DFE)`;
2. `R₀ = ρ(F)`, the largest modulus of a complex eigenvalue of `F`;
3. if `δ_i = δ`, `β_ij = β`, `ζ_ij = ζ`, `ξ_ij = ξ`, `f^br_ij = f^br` and `f^cr_ij = f^cr` for all
   `i, j`, then `R₀ = n (β / δ) ξ f^cr(0) / (ζ f^br(0) + ξ f^cr(0))`;
4. if `f^br_ij(0) = 0` for all `i, j`, then every `z^DFE_ij = 1` and `R₀ = ρ((β_ij / δ_i)_{i,j})`,
   the reproduction number of NIMFA on the static network;
5. (after their Theorem 2) if every `f^br_ij` is non-decreasing and every `f^cr_ij`
   non-increasing on `[0, 1]³` for the componentwise order, every `f^br_ij` and every `f^cr_ij` is
   continuous at `0` within `[0, 1]³`, and `R₀ < 1`, then the disease-free equilibrium
   `(0, z^DFE)` is Lyapunov stable (`Params.IsStableDFE`) and every solution tends to it
   (`Params.IsGloballyAttractingDFE`);
6. (after their Corollary 4) if `R₀ > 1` and every `f^br_ij` and every `f^cr_ij` is twice
   continuously differentiable on `[0, 1]³` (`ContDiffOn ℝ 2` on the cube, where the awareness
   functions are used), the disease-free equilibrium is not Lyapunov stable. The proof starts a
   solution at every feasible state: the right-hand side is then Lipschitz on the feasible box and
   points into it on its faces (`MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc`), so
   `Params.not_isStableDFE` applies.

Solutions (`Params.IsSolution`) are trajectories in the feasible region `[0, 1]^{n + n²}`,
differentiable at every `t > 0` and right-differentiable at `0`, with derivative given by the
model; equilibria (`Params.IsEquilibrium`) are feasible states at which every right-hand side
vanishes.

## Sources

- M. A. Achterberg, M. Sensi and S. Sottile, "A minimal model for multigroup adaptive SIS epidemics", Chaos 35 (2025) 033127 (numbering of arXiv:2407.17639v3): Section 2 (the model), Sections 3.2–3.3 (`z^DFE`, `F`, `R₀ = ρ(F)` in Eqs. (3)–(4), and the two special cases), Theorem 2 (item 5, which the source states without continuity at `0`) and Corollary 4 (item 6, whose proof the source defers to van den Driessche and Watmough, who assume twice continuously differentiable functions). The source's Theorem 5, an endemic equilibrium when the minimum row or column sum of `F` exceeds `1`, is false as stated (see the test file); `Params.exists_endemic_of_sum` proves it for continuous awareness functions and positive link creation, and `Params.exists_escape` gives a uniform escape from the disease-free equilibrium when `R₀ > 1`; both are derived here, not stated in the source.
