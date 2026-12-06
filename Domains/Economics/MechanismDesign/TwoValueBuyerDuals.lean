/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MechanismDesign.TwoValueBuyerCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Optimal dual characterization for the two-value buyer LP

For one buyer with equally likely values `1` and `3` and outside option `0`, price `3` earns
`3 / 2`, the maximum over all truthful, individually rational probability menus. This file
characterizes **all** real optimal dual vectors for two exact finite LP formulations of this
instance, without conflating the reduced 1D dual segment with unreduced certificate arrays that
carry paired normalization rows or identically-zero rows:

1. **The 8-row displayed LP** with columns `(z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻)` and
   rows `N⁺(L), N⁻(L), N⁺(H), N⁻(H), IR(L), IR(H), IC(H→L), IC(L→H)`. Because `N⁻ = -N⁺`, the
   column inequalities `Aᵀ y ≥ c` and the objective `b ⬝ y` see `(y 0, y 1)` and `(y 2, y 3)` only
   through the net normalization multipliers `U_L = y 0 - y 1` and `U_H = y 2 - y 3`. The sign
   constraint `y ≥ 0` is separate and is checked on each coordinate: replacing `(y 0, y 1) = (0, 0)`
   by `(-1/2, -1/2)` keeps every column sum and the objective but violates `y ≥ 0`. A real vector
   is an optimal dual if and only if `y ≥ 0`, `U_L = 0`, `U_H = 3 / 2`, `y 6 ∈ [1 / 4, 1 / 2]`,
   `y 4 = 1 / 2 + y 6`, `y 5 = 1 / 2 - y 6`, and `y 7 = 0` (`isDisplayOptimalDual_iff`). Under the
   zero-negative-row choice `y 1 = 0` and `y 3 = 0`, the optimal duals form the exact line segment
   `displayDualAt s` for `s ∈ [1 / 4, 1 / 2]` (`isDisplayOptimalDual_zeroNegNorm_iff`).
2. **The canonical compiled `FiniteSynthesisLP` formulation** (`TwoValueBuyerCertificate`:
   `Fin 1` agent, types `T1 = fun _ => Fin 2`, outcomes `Fin 2` with `0 = keep` and `1 = sell`,
   `dsicReq = ⟨true, true, false, false⟩`, enumerated by `eR` and `eC` via `FinEnum.equiv`).
   Its 8 columns are an exact permutation `colPerm` of the displayed columns preserving objective
   coefficients and signs. Its 20 rows split via `activeRow : Fin 8 ↪ Row T1 (Fin 2)` and
   `activeRowIdx : Row T1 (Fin 2) → Option (Fin 8)` into:
   - the 8 active rows matching `displayMatrix` and `displayRhs` entry-for-entry, and
   - 12 identically-zero rows (`rowCoeff = 0`, `rhs = 0`): the 2 diagonal DSIC rows `IC(L→L)` and
     `IC(H→H)`, the 4 always-allowed forbidden-outcome rows, the 4 disabled BIC rows, and the 2
     disabled interim-IR rows.

   Restriction `restrictCanonical` and zero-extension `extendToCanonical` prove that a real vector
   `y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ` is an optimal dual of the canonical compiled LP
   if and only if `restrictCanonical y` is an optimal dual of the 8-row displayed LP and every
   inactive zero-row multiplier is nonnegative (`isCanonicalOptimalDual_iff_display`,
   `isCanonicalOptimalDual_iff`, `isCanonicalOptimalDual_iff_decomp`). Setting both negative
   normalization rows and all 12 inactive zero rows to `0` recovers the exact 1D segment
   `canonicalDualAt s` for `s ∈ [1 / 4, 1 / 2]` (`isCanonicalOptimalDual_canonical_iff`).
   Moreover, because the canonical model retains keep columns (`z_Lk`, `z_Hk`), any negative net
   low normalization weight `U_L < 0` violates the low keep-column inequality
   (`canonical_neg_upper_fails_keep`). This is a column condition, independent of the sign
   condition: a negative net need not come from a negative entry, and the pair
   `(y(N⁺(L)), y(N⁻(L))) = (0, 1)` fails the keep column although both entries are nonnegative.

The families `displayDualAt s` and `canonicalDualAt s` (and their rational versions) are
candidates defined for every `s`; this file proves they are optimal duals exactly for
`1 / 4 ≤ s ≤ 1 / 2`. For both formulations, the exact rational checker accepts `displayDualAtQ s`
(respectively `canonicalDualAtQ s`) at gap `0` if and only if `1 / 4 ≤ s ∧ s ≤ 1 / 2`. At
`s = 1 / 2` the canonical dual equals `TwoValueBuyerCertificate.dualThree`, and every accepted
`canonicalDualAtQ s` certifies price `3` against all real rules feasible for `dsicReq`; by
`TwoValueBuyerCertificate.isFeasibleRule_menu_iff` these include every individually rational,
incentive-compatible `Screening.Menu` with sale probabilities in `[0, 1]`.

## Main results

* `TwoValueBuyerDuals.isDisplayOptimalDual_iff`: complete real characterization for the 8-row
  displayed LP in terms of `U_L = y 0 - y 1`, `U_H = y 2 - y 3`, and `y ≥ 0`.
* `TwoValueBuyerDuals.isDisplayOptimalDual_iff_shift`: equivalent parametric form as the
  canonical `[1 / 4, 1 / 2]` segment plus the two nonnegative `(N⁺, N⁻)` shift rays.
* `TwoValueBuyerDuals.isDisplayOptimalDual_zeroNegNorm_iff`: exact `[1 / 4, 1 / 2]` segment
  when `N⁻(L)` and `N⁻(H)` carry weight `0`.
* `TwoValueBuyerDuals.display_checks_dualAtQ_iff`: exact rational checker characterization across
  all `s : ℚ` for the 8-row displayed LP.
* `TwoValueBuyerDuals.rowCoeff_activeRow`, `TwoValueBuyerDuals.rowCoeff_of_inactive`: structural
  identification of the canonical `FiniteSynthesisLP` matrix as the permuted 8 active displayed
  rows plus 12 identically-zero rows.
* `TwoValueBuyerDuals.isCanonicalOptimalDual_iff_display`,
  `TwoValueBuyerDuals.isCanonicalOptimalDual_iff`,
  `TwoValueBuyerDuals.isCanonicalOptimalDual_iff_decomp`: complete real optimal-dual
  characterizations for the canonical 20-row `FiniteSynthesisLP` program, retaining paired
  normalization shifts and all 12 free nonnegative zero-row multipliers.
* `TwoValueBuyerDuals.isCanonicalOptimalDual_canonical_iff`: exact `[1 / 4, 1 / 2]` segment
  when `N⁻(L)`, `N⁻(H)`, and all 12 inactive zero rows carry weight `0`.
* `TwoValueBuyerDuals.canonical_checks_dualAtQ_iff`: exact rational checker characterization across
  all `s : ℚ` for `TwoValueBuyerCertificate.checks prior primalThree`.
* `TwoValueBuyerDuals.canonical_neg_upper_fails_keep`: a negative net low normalization weight
  violates the low keep-column dual inequality in the canonical full-simplex LP, whatever the
  signs of the two entries.
* `TwoValueBuyerDuals.canonical_optimalRule_of_dualAtQ`: real mechanism optimality of posted
  price `3` certified by `canonicalDualAtQ s` for any `s ∈ [1 / 4, 1 / 2]`.
-/

@[expose] public section

namespace MathlibExt.Economics.TwoValueBuyerDuals

open MathlibExt.Analysis.Convex
open MathlibExt.Economics.TwoValueBuyerCertificate
open MathlibExt.GameTheory.MechanismDesign.FiniteSynthesisLP

private theorem forall_fin_eight {P : Fin 8 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i
    fin_cases i <;> assumption

/-! ### Part 1: The 8-row displayed LP -/

/-- Constraint matrix of the 8-row displayed LP with columns
`(z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻)` and rows
`N⁺(L), N⁻(L), N⁺(H), N⁻(H), IR(L), IR(H), IC(H→L), IC(L→H)`. -/
def displayMatrix : Matrix (Fin 8) (Fin 8) ℚ :=
  ![ ![ 1,  1,  0,  0,  0,  0,  0,  0],
     ![-1, -1,  0,  0,  0,  0,  0,  0],
     ![ 0,  0,  1,  1,  0,  0,  0,  0],
     ![ 0,  0, -1, -1,  0,  0,  0,  0],
     ![-1,  0,  0,  0,  1, -1,  0,  0],
     ![ 0,  0, -3,  0,  0,  0,  1, -1],
     ![ 3,  0, -3,  0, -1,  1,  1, -1],
     ![-1,  0,  1,  0,  1, -1, -1,  1] ]

/-- Right-hand side of the 8-row displayed LP: `(1, -1, 1, -1, 0, 0, 0, 0)`. -/
def displayRhs : Fin 8 → ℚ := ![1, -1, 1, -1, 0, 0, 0, 0]

/-- Objective of the 8-row displayed LP under equal prior `(1 / 2, 1 / 2)`. -/
def displayObj : Fin 8 → ℚ := ![0, 0, 0, 0, 1 / 2, -1 / 2, 1 / 2, -1 / 2]

/-- Primal candidate for posted price `3`: `(0, 1, 1, 0, 0, 0, 3, 0)`. -/
def displayPrimalThree : Fin 8 → ℚ := ![0, 1, 1, 0, 0, 0, 3, 0]

/-- Real candidate dual `(0, 0, 3/2, 0, 1/2 + s, 1/2 - s, s, 0)` with `s = y(IC(H→L))` and zero
`N⁻` weights, defined for every real `s`. It is an optimal dual exactly when
`1 / 4 ≤ s ≤ 1 / 2` (`isDisplayOptimalDual_zeroNegNorm_iff`). For `s < 1 / 4` the low sell column
misses by `1 / 2 - 2 s` (by `1 / 2` at `s = 0`); for `s > 1 / 2` the high participation weight
`1 / 2 - s` is negative. -/
noncomputable def displayDualAt (s : ℝ) : Fin 8 → ℝ :=
  ![0, 0, 3 / 2, 0, 1 / 2 + s, 1 / 2 - s, s, 0]

/-- Rational version of the candidate `displayDualAt`, defined for every rational `s`; the exact
checker accepts it at gap `0` if and only if `1 / 4 ≤ s ≤ 1 / 2` (`display_checks_dualAtQ_iff`). -/
def displayDualAtQ (s : ℚ) : Fin 8 → ℚ :=
  ![0, 0, 3 / 2, 0, 1 / 2 + s, 1 / 2 - s, s, 0]

/-- Dual feasibility for the real cast of the 8-row displayed LP: `y ≥ 0` and `Aᵀ y ≥ c`. -/
def IsDisplayDualFeasible (y : Fin 8 → ℝ) : Prop :=
  (∀ r, 0 ≤ y r) ∧
    ∀ c, (displayObj c : ℝ) ≤
      Matrix.mulVec (Matrix.transpose (Matrix.map displayMatrix (fun q : ℚ => (q : ℝ)))) y c

/-- Dual optimality for the real cast of the 8-row displayed LP: `y` is dual-feasible, with
`b ⬝ y ≤ b ⬝ y'` for every dual-feasible `y'`. -/
def IsDisplayOptimalDual (y : Fin 8 → ℝ) : Prop :=
  IsDisplayDualFeasible y ∧
    ∀ y', IsDisplayDualFeasible y' →
      dotProduct (fun r => (displayRhs r : ℝ)) y ≤ dotProduct (fun r => (displayRhs r : ℝ)) y'

/-- The posted-price-`3` primal is rational-feasible in the 8-row displayed LP. -/
theorem displayPrimalThree_feasible :
    (∀ c, 0 ≤ displayPrimalThree c) ∧
      ∀ r, Matrix.mulVec displayMatrix displayPrimalThree r ≤ displayRhs r := by
  decide +kernel

/-- The posted-price-`3` primal achieves objective `3 / 2` in the 8-row displayed LP. -/
theorem displayPrimalThree_obj :
    dotProduct (fun c => (displayObj c : ℝ)) (fun c => (displayPrimalThree c : ℝ)) = 3 / 2 := by
  simp only [dotProduct, Fin.sum_univ_eight, displayObj, displayPrimalThree]
  norm_num

/-- Explicit expansion of the dual objective of the 8-row displayed LP:
`b ⬝ y = (y 0 - y 1) + (y 2 - y 3)`. -/
theorem display_dual_obj (y : Fin 8 → ℝ) :
    dotProduct (fun r => (displayRhs r : ℝ)) y = (y 0 - y 1) + (y 2 - y 3) := by
  simp only [dotProduct, Fin.sum_univ_eight, displayRhs]
  norm_num
  ring

private theorem display_mulVec_transpose (y : Fin 8 → ℝ) :
    let AT := Matrix.transpose (Matrix.map displayMatrix (fun q : ℚ => (q : ℝ)))
    Matrix.mulVec AT y 0 = (y 0 - y 1) - y 4 + 3 * y 6 - y 7 ∧
    Matrix.mulVec AT y 1 = y 0 - y 1 ∧
    Matrix.mulVec AT y 2 = (y 2 - y 3) - 3 * y 5 - 3 * y 6 + y 7 ∧
    Matrix.mulVec AT y 3 = y 2 - y 3 ∧
    Matrix.mulVec AT y 4 = y 4 - y 6 + y 7 ∧
    Matrix.mulVec AT y 5 = -y 4 + y 6 - y 7 ∧
    Matrix.mulVec AT y 6 = y 5 + y 6 - y 7 ∧
    Matrix.mulVec AT y 7 = -y 5 - y 6 + y 7 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Matrix.transpose, Matrix.map,
      Matrix.of_apply, displayMatrix]; ring)

/-- **Dual feasibility of the 8-row displayed LP, column by column.** With `U_L = y 0 - y 1` and
`U_H = y 2 - y 3`, a real vector `y` is dual-feasible if and only if `y ≥ 0` (every coordinate),
`U_L ≥ 0` and `U_H ≥ 0` (keep columns), `U_L - y 4 + 3 y 6 - y 7 ≥ 0` (low sell column),
`U_H - 3 y 5 - 3 y 6 + y 7 ≥ 0` (high sell column), and the two charge equalities
`y 4 - y 6 + y 7 = 1 / 2` and `y 5 + y 6 - y 7 = 1 / 2`. Each equality combines the inequalities
of the positive and negative part of one charge. -/
theorem isDisplayDualFeasible_iff (y : Fin 8 → ℝ) :
    IsDisplayDualFeasible y ↔
      (∀ r, 0 ≤ y r) ∧
      0 ≤ (y 0 - y 1) - y 4 + 3 * y 6 - y 7 ∧
      0 ≤ y 0 - y 1 ∧
      0 ≤ (y 2 - y 3) - 3 * y 5 - 3 * y 6 + y 7 ∧
      0 ≤ y 2 - y 3 ∧
      y 4 - y 6 + y 7 = 1 / 2 ∧
      y 5 + y 6 - y 7 = 1 / 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := display_mulVec_transpose y
  unfold IsDisplayDualFeasible
  refine and_congr_right fun _ => ?_
  rw [forall_fin_eight]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, displayObj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Rat.cast_zero, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_neg]
  constructor
  · rintro ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    exact ⟨c0, c1, c2, c3, by linarith, by linarith⟩
  · rintro ⟨c0, c1, c2, c3, eL, eH⟩
    exact ⟨c0, c1, c2, c3, by linarith, by linarith, by linarith, by linarith⟩

/-- **Weak duality lower bound.** Every dual-feasible vector of the 8-row displayed LP has dual
objective at least `3 / 2`. -/
theorem display_dual_value_ge {y : Fin 8 → ℝ} (hy : IsDisplayDualFeasible y) :
    3 / 2 ≤ dotProduct (fun r => (displayRhs r : ℝ)) y := by
  have hx0 : ∀ c, 0 ≤ (displayPrimalThree c : ℝ) :=
    fun c => Rat.cast_nonneg.mpr (displayPrimalThree_feasible.1 c)
  have hAx : ∀ r, Matrix.mulVec (Matrix.map displayMatrix (fun q : ℚ => (q : ℝ)))
      (fun c => (displayPrimalThree c : ℝ)) r ≤ (displayRhs r : ℝ) := by
    intro r
    rw [show Matrix.mulVec (Matrix.map displayMatrix (fun q : ℚ => (q : ℝ)))
        (fun c => (displayPrimalThree c : ℝ)) r =
        ((Matrix.mulVec displayMatrix displayPrimalThree r : ℚ) : ℝ) from
      (RingHom.map_mulVec (Rat.castHom ℝ) displayMatrix displayPrimalThree r).symm]
    exact Rat.cast_le.mpr (displayPrimalThree_feasible.2 r)
  have hwd := LPWeakDuality.weak_linear_programming_duality _ _ _ hx0 hAx hy.1 hy.2
  rwa [displayPrimalThree_obj] at hwd

/-- Every point `displayDualAt s` with `s ∈ [1 / 4, 1 / 2]` is dual-feasible with objective
`3 / 2`. -/
theorem displayDualAt_feasible {s : ℝ} (hlo : 1 / 4 ≤ s) (hhi : s ≤ 1 / 2) :
    IsDisplayDualFeasible (displayDualAt s) ∧
      dotProduct (fun r => (displayRhs r : ℝ)) (displayDualAt s) = 3 / 2 := by
  constructor
  · rw [isDisplayDualFeasible_iff]
    refine ⟨fun r => ?_, by simp [displayDualAt]; linarith, by simp [displayDualAt],
      by simp [displayDualAt]; linarith, by norm_num [displayDualAt],
      by simp [displayDualAt], by simp [displayDualAt]⟩
    fin_cases r <;> simp [displayDualAt] <;> linarith
  · rw [display_dual_obj]
    simp [displayDualAt]

/-- A vector is an optimal dual of the 8-row displayed LP iff it is dual-feasible and attains the
optimal value `3 / 2`. -/
theorem isDisplayOptimalDual_iff_value_eq (y : Fin 8 → ℝ) :
    IsDisplayOptimalDual y ↔
      IsDisplayDualFeasible y ∧ dotProduct (fun r => (displayRhs r : ℝ)) y = 3 / 2 := by
  constructor
  · rintro ⟨hy, hopt⟩
    have hge := display_dual_value_ge hy
    obtain ⟨hf, hv⟩ := displayDualAt_feasible (s := 1 / 2) (by norm_num) (by norm_num)
    have hle := hopt _ hf
    rw [hv] at hle
    exact ⟨hy, le_antisymm hle hge⟩
  · rintro ⟨hy, hv⟩
    exact ⟨hy, fun y' hy' => hv.le.trans (display_dual_value_ge hy')⟩

/-- **Complete real optimal-dual characterization (8-row displayed LP).** A real vector `y : Fin 8
→ ℝ` is an optimal dual of the 8-row displayed LP if and only if `y ≥ 0`, `y 0 - y 1 = 0`
(`U_L = 0`), `y 2 - y 3 = 3 / 2` (`U_H = 3 / 2`), `y 6 ∈ [1 / 4, 1 / 2]`, `y 4 = 1 / 2 + y 6`,
`y 5 = 1 / 2 - y 6`, and `y 7 = 0` (zero weight on the slack row `IC(L→H)`). -/
theorem isDisplayOptimalDual_iff (y : Fin 8 → ℝ) :
    IsDisplayOptimalDual y ↔
      (∀ r, 0 ≤ y r) ∧
      y 0 - y 1 = 0 ∧
      y 2 - y 3 = 3 / 2 ∧
      1 / 4 ≤ y 6 ∧ y 6 ≤ 1 / 2 ∧
      y 4 = 1 / 2 + y 6 ∧
      y 5 = 1 / 2 - y 6 ∧
      y 7 = 0 := by
  rw [isDisplayOptimalDual_iff_value_eq, isDisplayDualFeasible_iff, display_dual_obj]
  constructor
  · rintro ⟨⟨hy, c0, c1, c2, c3, eL, eH⟩, hval⟩
    have hy5 : 0 ≤ y 5 := hy 5
    have hy7 : 0 ≤ y 7 := hy 7
    have hU_H_ge : 3 / 2 + 2 * y 7 ≤ y 2 - y 3 := by linarith
    have hU_L : y 0 - y 1 = 0 := by linarith
    have hy7_eq : y 7 = 0 := by linarith
    have hU_H : y 2 - y 3 = 3 / 2 := by linarith
    have hy4 : y 4 = 1 / 2 + y 6 := by linarith
    have hy5_eq : y 5 = 1 / 2 - y 6 := by linarith
    have hy6_lo : 1 / 4 ≤ y 6 := by linarith
    have hy6_hi : y 6 ≤ 1 / 2 := by linarith
    exact ⟨hy, hU_L, hU_H, hy6_lo, hy6_hi, hy4, hy5_eq, hy7_eq⟩
  · rintro ⟨hy, hUL, hUH, hlo, hhi, hy4, hy5, hy7⟩
    refine ⟨⟨hy, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith

/-- **Exact line segment under zero `N⁻` weights (8-row displayed LP).** When the negative
normalization rows `N⁻(L)` (`y 1`) and `N⁻(H)` (`y 3`) carry weight `0`, the optimal duals are
precisely `displayDualAt s` for `s ∈ [1 / 4, 1 / 2]`. -/
theorem isDisplayOptimalDual_zeroNegNorm_iff (y : Fin 8 → ℝ) (h1 : y 1 = 0) (h3 : y 3 = 0) :
    IsDisplayOptimalDual y ↔ ∃ s : ℝ, 1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧ y = displayDualAt s := by
  rw [isDisplayOptimalDual_iff]
  constructor
  · rintro ⟨-, hUL, hUH, hlo, hhi, hy4, hy5, hy7⟩
    refine ⟨y 6, hlo, hhi, ?_⟩
    funext r
    fin_cases r <;> simp [displayDualAt] <;> linarith
  · rintro ⟨s, hlo, hhi, rfl⟩
    refine ⟨fun r => ?_, by simp [displayDualAt], by simp [displayDualAt],
      by simpa [displayDualAt] using hlo, by simpa [displayDualAt] using hhi,
      by simp [displayDualAt], by simp [displayDualAt], by simp [displayDualAt]⟩
    fin_cases r <;> simp [displayDualAt] <;> linarith

/-- **Parametric characterization with both normalization shift rays (8-row displayed LP).**
Every real optimal dual of the 8-row displayed LP is a point on the canonical zero-`N⁻` segment
`s ∈ [1 / 4, 1 / 2]` plus arbitrary nonnegative shifts `tL ≥ 0` on `(N⁺(L), N⁻(L))` and `tH ≥ 0`
on `(N⁺(H), N⁻(H))`. -/
theorem isDisplayOptimalDual_iff_shift (y : Fin 8 → ℝ) :
    IsDisplayOptimalDual y ↔
      ∃ s tL tH : ℝ,
        1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧ 0 ≤ tL ∧ 0 ≤ tH ∧
        y = ![tL, tL, 3 / 2 + tH, tH, 1 / 2 + s, 1 / 2 - s, s, 0] := by
  rw [isDisplayOptimalDual_iff]
  constructor
  · rintro ⟨hy, hUL, hUH, hlo, hhi, hy4, hy5, hy7⟩
    refine ⟨y 6, y 1, y 3, hlo, hhi, hy 1, hy 3, ?_⟩
    funext r
    fin_cases r <;> simp <;> linarith
  · rintro ⟨s, tL, tH, hlo, hhi, htL, htH, rfl⟩
    refine ⟨fun r => ?_, by simp, by simp, by simpa using hlo, by simpa using hhi,
      by simp, by simp, by simp⟩
    fin_cases r <;> simp <;> linarith

/-- Starting from `displayDualAt s` with `s ∈ [1 / 4, 1 / 2]`, shifting the paired normalization
rows `(y 0, y 1)` by `tL ≥ 0` and `(y 2, y 3)` by `tH ≥ 0` yields further optimal duals in the
8-row displayed LP, showing that the `y 1 = y 3 = 0` condition is needed to reduce the optimal
dual set to the 1D segment `displayDualAt`. -/
theorem display_negNorm_shift_optimal {s tL tH : ℝ} (hlo : 1 / 4 ≤ s) (hhi : s ≤ 1 / 2)
    (htL : 0 ≤ tL) (htH : 0 ≤ tH) :
    IsDisplayOptimalDual ![tL, tL, 3 / 2 + tH, tH, 1 / 2 + s, 1 / 2 - s, s, 0] :=
  (isDisplayOptimalDual_iff_shift _).2 ⟨s, tL, tH, hlo, hhi, htL, htH, rfl⟩

/-- Casting `displayDualAtQ s` to `ℝ` gives `displayDualAt (s : ℝ)`. -/
theorem cast_displayDualAtQ (s : ℚ) :
    (fun r => (displayDualAtQ s r : ℝ)) = displayDualAt (s : ℝ) := by
  funext r
  fin_cases r <;> simp [displayDualAtQ, displayDualAt]

/-- **Exact rational checker characterization (8-row displayed LP).** For every rational `s : ℚ`,
the exact rational gap checker accepts `(displayPrimalThree, displayDualAtQ s)` at gap `0` if
and only if `1 / 4 ≤ s ∧ s ≤ 1 / 2`. -/
theorem display_checks_dualAtQ_iff (s : ℚ) :
    RationalLPCertificate.checksLPGap 8 8 displayMatrix displayRhs displayObj
        displayPrimalThree (displayDualAtQ s) 0 = true ↔
      1 / 4 ≤ s ∧ s ≤ 1 / 2 := by
  have h14 : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
  have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have h32 : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
  constructor
  · intro h
    obtain ⟨-, hD, -, hoptD⟩ :=
      RationalLPCertificate.optimal_of_checks_zero _ _ _ _ _ _ _ h
    have hopt : IsDisplayOptimalDual (displayDualAt (s : ℝ)) := by
      rw [← cast_displayDualAtQ]
      exact ⟨hD, fun y' hy' => hoptD y' hy'.1 hy'.2⟩
    obtain ⟨-, -, -, hlo, hhi, -, -, -⟩ := (isDisplayOptimalDual_iff _).1 hopt
    simp only [displayDualAt, Matrix.cons_val] at hlo hhi
    rw [← h14] at hlo
    rw [← h12] at hhi
    exact ⟨Rat.cast_le.mp hlo, Rat.cast_le.mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    rw [RationalLPCertificate.checksLPGap_eq_true_iff]
    have hloR : (1 / 4 : ℝ) ≤ (s : ℝ) := h14 ▸ Rat.cast_le.mpr hlo
    have hhiR : (s : ℝ) ≤ 1 / 2 := h12 ▸ Rat.cast_le.mpr hhi
    obtain ⟨⟨hyR, hAtyR⟩, hvR⟩ := displayDualAt_feasible hloR hhiR
    rw [← cast_displayDualAtQ] at hyR hAtyR hvR
    have hprObj : dotProduct displayObj displayPrimalThree = 3 / 2 := by decide +kernel
    have hyQ : ∀ r, 0 ≤ displayDualAtQ s r := fun r => Rat.cast_nonneg.mp (hyR r)
    have hAtyQ : ∀ c, displayObj c ≤
        Matrix.mulVec (Matrix.transpose displayMatrix) (displayDualAtQ s) c := by
      intro c
      have h := hAtyR c
      rw [show Matrix.mulVec
          (Matrix.transpose (Matrix.map displayMatrix (fun q : ℚ => (q : ℝ))))
          (fun r => (displayDualAtQ s r : ℝ)) c =
          ((Matrix.mulVec (Matrix.transpose displayMatrix) (displayDualAtQ s) c : ℚ) : ℝ) by
        rw [← Matrix.transpose_map]
        exact (RingHom.map_mulVec (Rat.castHom ℝ) (Matrix.transpose displayMatrix)
          (displayDualAtQ s) c).symm] at h
      exact Rat.cast_le.mp h
    have hvQ : dotProduct displayRhs (displayDualAtQ s) = 3 / 2 := by
      rw [show dotProduct (fun r => (displayRhs r : ℝ)) (fun r => (displayDualAtQ s r : ℝ)) =
          ((dotProduct displayRhs (displayDualAtQ s) : ℚ) : ℝ) from
        (RingHom.map_dotProduct (Rat.castHom ℝ) displayRhs (displayDualAtQ s)).symm, ← h32] at hvR
      exact Rat.cast_injective hvR
    exact ⟨displayPrimalThree_feasible.1, displayPrimalThree_feasible.2, hyQ, hAtyQ,
      by rw [hvQ, hprObj]; norm_num, by rw [hvQ, hprObj]; norm_num⟩

/-! ### Part 2: Canonical `FiniteSynthesisLP` two-type DSIC/ex-post IR program -/

/-- The low-type report profile (`0`). -/
def rL : Profile T1 := fun _ => 0

/-- The high-type report profile (`1`). -/
def rH : Profile T1 := fun _ => 1

private theorem profile_eq_rL_or_rH (r : Profile T1) : r = rL ∨ r = rH := by
  have h : r 0 = 0 ∨ r 0 = 1 := by
    rcases Fin.eq_zero_or_eq_succ (r 0) with h0 | ⟨k, hk⟩
    · exact Or.inl h0
    · fin_cases k
      exact Or.inr hk
  rcases h with h | h
  · left; funext i; fin_cases i; exact h
  · right; funext i; fin_cases i; exact h

/-- Enumerated constraint matrix of the canonical equal-prior two-value buyer LP. -/
def buyerFinMatrix :
    Matrix (Fin (FinEnum.card (Row T1 (Fin 2)))) (Fin (FinEnum.card (Col T1 (Fin 2)))) ℚ :=
  finMatrix dsicReq (buyerInstance prior) eR eC

/-- Enumerated right-hand side of the canonical equal-prior two-value buyer LP. -/
def buyerFinRhs : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  finRhs dsicReq (buyerInstance prior) eR

/-- Enumerated objective of the canonical equal-prior two-value buyer LP. -/
def buyerFinObj : Fin (FinEnum.card (Col T1 (Fin 2))) → ℚ :=
  finObjective (buyerInstance prior) eC

/-! #### Explicit column bijection and active-row embedding into `FiniteSynthesisLP` -/

/-- Column bijection from the displayed ordering
`(z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻)` to canonical `Col T1 (Fin 2)`. -/
def colPerm : Fin 8 ≃ Col T1 (Fin 2) where
  toFun
    | 0 => .inl (rL, 1)
    | 1 => .inl (rL, 0)
    | 2 => .inl (rH, 1)
    | 3 => .inl (rH, 0)
    | 4 => .inr (.inl (rL, 0))
    | 5 => .inr (.inr (rL, 0))
    | 6 => .inr (.inl (rH, 0))
    | 7 => .inr (.inr (rH, 0))
  invFun
    | .inl (r, o) =>
        if r 0 = 0 then (if o = 1 then 0 else 1) else (if o = 1 then 2 else 3)
    | .inr (.inl (r, _)) => if r 0 = 0 then 4 else 6
    | .inr (.inr (r, _)) => if r 0 = 0 then 5 else 7
  left_inv c := by fin_cases c <;> decide
  right_inv col := by
    rcases col with ⟨r, o⟩ | ⟨r, i⟩ | ⟨r, i⟩
    · rcases profile_eq_rL_or_rH r with rfl | rfl <;> fin_cases o <;> rfl
    · rcases profile_eq_rL_or_rH r with rfl | rfl <;> fin_cases i <;> rfl
    · rcases profile_eq_rL_or_rH r with rfl | rfl <;> fin_cases i <;> rfl

/-- Embedding of the 8 active displayed rows
`N⁺(L), N⁻(L), N⁺(H), N⁻(H), IR(L), IR(H), IC(H→L), IC(L→H)` into canonical `Row T1 (Fin 2)`. -/
def activeRowFun : Fin 8 → Row T1 (Fin 2)
  | 0 => .inl rL
  | 1 => .inr (.inl rL)
  | 2 => .inl rH
  | 3 => .inr (.inl rH)
  | 4 => .inr (.inr (.inr (.inr (.inl (0, rL)))))
  | 5 => .inr (.inr (.inr (.inr (.inl (0, rH)))))
  | 6 => .inr (.inr (.inr (.inl ⟨0, rH, 0⟩)))
  | 7 => .inr (.inr (.inr (.inl ⟨0, rL, 1⟩)))

/-- Partial inverse identifying the 8 active rows of `Row T1 (Fin 2)` and mapping all 12
identically-zero rows (2 diagonal DSIC, 4 always-allowed forbidden-outcome, 4 disabled BIC, 2
disabled interim-IR) to `none`. -/
def activeRowIdx : Row T1 (Fin 2) → Option (Fin 8)
  | .inl r => some (if r 0 = 0 then 0 else 2)
  | .inr (.inl r) => some (if r 0 = 0 then 1 else 3)
  | .inr (.inr (.inl _)) => none
  | .inr (.inr (.inr (.inl ⟨_, r, θ'⟩))) =>
      if r 0 = 1 ∧ θ' = 0 then some 6
      else if r 0 = 0 ∧ θ' = 1 then some 7
      else none
  | .inr (.inr (.inr (.inr (.inl (_, r))))) => some (if r 0 = 0 then 4 else 5)
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) => none
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => none

/-- `activeRowIdx` is a left inverse to `activeRowFun`. This is the same identity as
`activeRowIdx_activeRow`, stated for the raw function; both are kept as simp lemmas because simp
does not rewrite the bundled embedding `activeRow i` to `activeRowFun i`. -/
@[simp] theorem activeRowIdx_activeRowFun (i : Fin 8) :
    activeRowIdx (activeRowFun i) = some i := by
  fin_cases i <;> decide

/-- `activeRowFun` as an injection `Fin 8 ↪ Row T1 (Fin 2)`. -/
def activeRow : Fin 8 ↪ Row T1 (Fin 2) where
  toFun := activeRowFun
  inj' i j h := by
    have h' := congrArg activeRowIdx h
    simpa [activeRowIdx_activeRowFun] using h'

/-- `activeRowIdx` is a left inverse to `activeRow` (the bundled form of
`activeRowIdx_activeRowFun`). -/
@[simp] theorem activeRowIdx_activeRow (i : Fin 8) :
    activeRowIdx (activeRow i) = some i :=
  activeRowIdx_activeRowFun i

/-- Every row with `activeRowIdx j = some i` is `activeRow i`. -/
theorem eq_activeRow_of_activeRowIdx {j : Row T1 (Fin 2)} {i : Fin 8}
    (h : activeRowIdx j = some i) : j = activeRow i := by
  rcases j with r | r | ⟨r, o⟩ | ⟨a, r, θ'⟩ | ⟨a, r⟩ | ⟨a, θ, θ'⟩ | ⟨a, θ⟩
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;>
      simp only [activeRowIdx, rL, rH, Option.some.injEq] at h <;> subst h <;> rfl
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;>
      simp only [activeRowIdx, rL, rH, Option.some.injEq] at h <;> subst h <;> rfl
  · simp [activeRowIdx] at h
  · fin_cases a
    rcases profile_eq_rL_or_rH r with rfl | rfl <;> fin_cases θ' <;>
      simp only [activeRowIdx, rL, rH] at h
    · cases h
    · cases h; rfl
    · cases h; rfl
    · cases h
  · fin_cases a
    rcases profile_eq_rL_or_rH r with rfl | rfl <;>
      simp only [activeRowIdx, rL, rH, Option.some.injEq] at h <;> subst h <;> rfl
  · simp [activeRowIdx] at h
  · simp [activeRowIdx] at h

/-- **Active matrix equivalence.** On the 8 active rows and permuted columns, the canonical
`FiniteSynthesisLP` matrix agrees entry-for-entry with `displayMatrix`. -/
theorem rowCoeff_activeRow (i c : Fin 8) :
    rowCoeff dsicReq (buyerInstance prior) (activeRow i) (colPerm c) = displayMatrix i c := by
  fin_cases i <;> fin_cases c <;> decide +kernel

/-- **Active RHS equivalence.** On the 8 active rows, the canonical `FiniteSynthesisLP` RHS agrees
with `displayRhs`. -/
theorem rhs_activeRow (i : Fin 8) :
    rhs dsicReq (buyerInstance prior) (activeRow i) = displayRhs i := by
  fin_cases i <;> decide +kernel

/-- **Objective equivalence.** Under `colPerm`, the canonical `FiniteSynthesisLP` objective agrees
with `displayObj`. -/
theorem objectiveCoeff_colPerm (c : Fin 8) :
    objectiveCoeff (buyerInstance prior) (colPerm c) = displayObj c := by
  fin_cases c <;> decide +kernel

/-- **Primal equivalence.** Under `colPerm`, the canonical encoding of posted price `3` agrees with
`displayPrimalThree`. -/
theorem encode_priceThree_colPerm (c : Fin 8) :
    encode (ruleQ ![0, 1]) (ruleT ![0, 3]) (colPerm c) = displayPrimalThree c := by
  fin_cases c <;> decide +kernel

/-- **Inactive rows vanish identically.** Every row with `activeRowIdx j = none` (diagonal DSIC,
always-allowed forbidden outcome, disabled BIC, and disabled interim IR) is an all-zero row in
`FiniteSynthesisLP`. -/
theorem rowCoeff_of_inactive (j : Row T1 (Fin 2)) (hj : activeRowIdx j = none)
    (col : Col T1 (Fin 2)) :
    rowCoeff dsicReq (buyerInstance prior) j col = 0 := by
  rcases j with r | r | ⟨r, o⟩ | ⟨a, r, θ'⟩ | ⟨a, r⟩ | ⟨a, θ, θ'⟩ | ⟨a, θ⟩
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH] at hj
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH] at hj
  · simp [rowCoeff, buyerInstance]
  · fin_cases a
    rcases profile_eq_rL_or_rH r with rfl | rfl <;> fin_cases θ' <;>
      simp [activeRowIdx, rL, rH] at hj
    · have hupd : Function.update rL 0 0 = rL := by funext i; fin_cases i; simp [rL]
      simp [rowCoeff, dsicReq, hupd]
    · have hupd : Function.update rH 0 1 = rH := by funext i; fin_cases i; simp [rH]
      simp [rowCoeff, dsicReq, hupd]
  · fin_cases a
    rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH] at hj
  · simp [rowCoeff, dsicReq]
  · simp [rowCoeff, dsicReq]

/-- **Inactive RHS vanishes identically.** Every inactive row has right-hand side `0`. -/
theorem rhs_of_inactive (j : Row T1 (Fin 2)) (hj : activeRowIdx j = none) :
    rhs dsicReq (buyerInstance prior) j = 0 := by
  rcases j with r | r | ⟨r, o⟩ | ⟨a, r, θ'⟩ | ⟨a, r⟩ | ⟨a, θ, θ'⟩ | ⟨a, θ⟩
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH] at hj
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH] at hj
  · rfl
  · rfl
  · fin_cases a
    rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH] at hj
  · rfl
  · simp [rhs, dsicReq]

/-- Exact classification of the 12 inactive zero rows: a row has `activeRowIdx j = none` iff it is
one of the 4 forbidden-outcome rows, one of the 2 diagonal DSIC rows, one of the 4 disabled BIC
rows, or one of the 2 disabled interim-IR rows. -/
theorem activeRowIdx_eq_none_iff (j : Row T1 (Fin 2)) :
    activeRowIdx j = none ↔
      (∃ r o, j = .inr (.inr (.inl (r, o)))) ∨
      (∃ i r, j = .inr (.inr (.inr (.inl ⟨i, r, r i⟩)))) ∨
      (∃ i θ θ', j = .inr (.inr (.inr (.inr (.inr (.inl ⟨i, θ, θ'⟩)))))) ∨
      (∃ i θ, j = .inr (.inr (.inr (.inr (.inr (.inr ⟨i, θ⟩)))))) := by
  rcases j with r | r | ⟨r, o⟩ | ⟨a, r, θ'⟩ | ⟨a, r⟩ | ⟨a, θ, θ'⟩ | ⟨a, θ⟩
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH]
  · rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH]
  · simp [activeRowIdx]
  · fin_cases a
    rcases profile_eq_rL_or_rH r with rfl | rfl <;> fin_cases θ' <;>
      simp [activeRowIdx, rL, rH]
  · fin_cases a
    rcases profile_eq_rL_or_rH r with rfl | rfl <;> simp [activeRowIdx, rL, rH]
  · simp [activeRowIdx]
  · simp [activeRowIdx]

/-! #### Restriction, zero-extension, and real dual characterization on `FiniteSynthesisLP` -/

/-- Dual feasibility for the real cast of the canonical enumerated `FiniteSynthesisLP` two-value
buyer program: `y ≥ 0` and `Aᵀ y ≥ c`. -/
def IsCanonicalDualFeasible (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) : Prop :=
  (∀ r, 0 ≤ y r) ∧
    ∀ c, (buyerFinObj c : ℝ) ≤
      Matrix.mulVec (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ)))) y c

/-- Dual optimality for the real cast of the canonical enumerated `FiniteSynthesisLP` two-value
buyer program: `y` is dual-feasible, with `b ⬝ y ≤ b ⬝ y'` for every dual-feasible `y'`. -/
def IsCanonicalOptimalDual (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) : Prop :=
  IsCanonicalDualFeasible y ∧
    ∀ y', IsCanonicalDualFeasible y' →
      dotProduct (fun r => (buyerFinRhs r : ℝ)) y ≤
        dotProduct (fun r => (buyerFinRhs r : ℝ)) y'

/-- Restrict a canonical 20-row dual vector to the 8 active displayed rows. -/
def restrictCanonical (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) : Fin 8 → ℝ :=
  fun i => y (eR (activeRow i))

/-- Zero-extend an 8-row displayed dual vector to the canonical 20-row space (setting all 12
inactive zero rows to `0`). -/
def extendToCanonical (y : Fin 8 → ℝ) : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ :=
  fun r => match activeRowIdx (eR.symm r) with
    | some i => y i
    | none => 0

/-- Rational zero-extension of an 8-row displayed dual vector to the canonical 20-row space. -/
def extendToCanonicalQ (y : Fin 8 → ℚ) : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  fun r => match activeRowIdx (eR.symm r) with
    | some i => y i
    | none => 0

/-- Real canonical candidate dual: the zero-extension of the candidate `displayDualAt s`, defined
for every real `s`. It is an optimal dual exactly when `1 / 4 ≤ s ≤ 1 / 2`
(`isCanonicalOptimalDual_canonical_iff`). -/
noncomputable def canonicalDualAt (s : ℝ) : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ :=
  extendToCanonical (displayDualAt s)

/-- Rational canonical candidate dual, defined for every rational `s`; the checker accepts it at
gap `0` if and only if `1 / 4 ≤ s ≤ 1 / 2` (`canonical_checks_dualAtQ_iff`). -/
def canonicalDualAtQ (s : ℚ) : Fin (FinEnum.card (Row T1 (Fin 2))) → ℚ :=
  extendToCanonicalQ (displayDualAtQ s)

/-- `canonicalDualAtQ s` agrees with `TwoValueBuyerCertificate.dual` at
`upper = ![0, 3 / 2]`, `lower = 0`, `ir = ![1 / 2 + s, 1 / 2 - s]`, `ic = ![![0, 0], ![s, 0]]`. -/
theorem canonicalDualAtQ_eq_dual (s : ℚ) :
    canonicalDualAtQ s = dual ![0, 3 / 2] 0 ![1 / 2 + s, 1 / 2 - s] ![![0, 0], ![s, 0]] := by
  funext r
  rw [← eR.apply_symm_apply r]
  rcases eR.symm r with p | p | ⟨p, o⟩ | ⟨a, p, θ'⟩ | ⟨a, p⟩ | ⟨a, θ, θ'⟩ | ⟨a, θ⟩
  · rcases profile_eq_rL_or_rH p with rfl | rfl <;>
      simp [canonicalDualAtQ, extendToCanonicalQ, displayDualAtQ, dual, rowWeights, activeRowIdx,
        rL, rH]
  · rcases profile_eq_rL_or_rH p with rfl | rfl <;>
      simp [canonicalDualAtQ, extendToCanonicalQ, displayDualAtQ, dual, rowWeights, activeRowIdx,
        rL, rH]
  · simp [canonicalDualAtQ, extendToCanonicalQ, dual, rowWeights, activeRowIdx]
  · fin_cases a
    rcases profile_eq_rL_or_rH p with rfl | rfl <;> fin_cases θ' <;>
      simp [canonicalDualAtQ, extendToCanonicalQ, displayDualAtQ, dual, rowWeights, activeRowIdx,
        rL, rH]
  · fin_cases a
    rcases profile_eq_rL_or_rH p with rfl | rfl <;>
      simp [canonicalDualAtQ, extendToCanonicalQ, displayDualAtQ, dual, rowWeights, activeRowIdx,
        rL, rH]
  · simp [canonicalDualAtQ, extendToCanonicalQ, dual, rowWeights, activeRowIdx]
  · simp [canonicalDualAtQ, extendToCanonicalQ, dual, rowWeights, activeRowIdx]

/-- At the upper endpoint `s = 1 / 2`, `canonicalDualAtQ` equals
`TwoValueBuyerCertificate.dualThree`. -/
theorem canonicalDualAtQ_half : canonicalDualAtQ (1 / 2) = dualThree := by
  rw [canonicalDualAtQ_eq_dual]
  unfold dualThree dual
  congr 1
  funext j
  rcases j with p | p | ⟨p, o⟩ | ⟨a, p, θ'⟩ | ⟨a, p⟩ | ⟨a, θ, θ'⟩ | ⟨a, θ⟩ <;>
    try rfl
  · fin_cases a
    rcases profile_eq_rL_or_rH p with rfl | rfl <;> norm_num [rowWeights, rL, rH]

/-- Restricting a zero-extension recovers the original 8-row dual vector. -/
@[simp] theorem restrictCanonical_extendToCanonical (y : Fin 8 → ℝ) :
    restrictCanonical (extendToCanonical y) = y := by
  funext i
  simp [restrictCanonical, extendToCanonical, activeRowIdx_activeRow]

/-- Casting `extendToCanonicalQ y` to `ℝ` equals `extendToCanonical` of the cast. -/
theorem cast_extendToCanonicalQ (y : Fin 8 → ℚ) :
    (fun r => (extendToCanonicalQ y r : ℝ)) = extendToCanonical (fun i => (y i : ℝ)) := by
  funext r
  simp only [extendToCanonicalQ, extendToCanonical]
  cases activeRowIdx (eR.symm r) <;> simp

/-- Casting `canonicalDualAtQ s` to `ℝ` gives `canonicalDualAt (s : ℝ)`. -/
theorem cast_canonicalDualAtQ (s : ℚ) :
    (fun r => (canonicalDualAtQ s r : ℝ)) = canonicalDualAt (s : ℝ) := by
  rw [canonicalDualAtQ, cast_extendToCanonicalQ, cast_displayDualAtQ, canonicalDualAt]

/-- Helper: summing any function on `Row T1 (Fin 2)` that vanishes on inactive rows reduces to a
sum over the 8 active rows. -/
private theorem sum_buyerRow_of_inactive_zero (f : Row T1 (Fin 2) → ℝ)
    (h0 : ∀ j, activeRowIdx j = none → f j = 0) :
    ∑ j : Row T1 (Fin 2), f j = ∑ i : Fin 8, f (activeRow i) := by
  classical
  have hsub : Finset.univ.image (activeRow : Fin 8 → Row T1 (Fin 2)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab => activeRow.injective hab)]
  · intro j _ hj
    cases hidx : activeRowIdx j with
    | none => exact h0 j hidx
    | some i =>
        exfalso
        exact hj (Finset.mem_image.2
          ⟨i, Finset.mem_univ i, (eq_activeRow_of_activeRowIdx hidx).symm⟩)

/-- **Transpose-product identity.** Under `colPerm`, the canonical `FiniteSynthesisLP` dual column
sums equal the 8-row displayed dual column sums of `restrictCanonical y`. -/
theorem canonical_mulVec_transpose (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) (c : Fin 8) :
    Matrix.mulVec (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ)))) y
        (eC (colPerm c)) =
      Matrix.mulVec (Matrix.transpose (Matrix.map displayMatrix (fun q : ℚ => (q : ℝ))))
        (restrictCanonical y) c := by
  rw [Matrix.mulVec, dotProduct, ← eR.sum_comp]
  have hterm : ∀ j : Row T1 (Fin 2),
      Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ)))
          (eC (colPerm c)) (eR j) * y (eR j) =
        ((rowCoeff dsicReq (buyerInstance prior) j (colPerm c) : ℚ) : ℝ) * y (eR j) := by
    intro j
    simp [buyerFinMatrix, finMatrix, Matrix.reindex_apply, matrix]
  simp_rw [hterm]
  rw [sum_buyerRow_of_inactive_zero _ (fun j hj => by rw [rowCoeff_of_inactive j hj]; simp)]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    restrictCanonical, rowCoeff_activeRow]

/-- **Keep-column obstruction to a negative net low normalization weight.** In the canonical
full-simplex LP, any vector with `y(N⁺(L)) - y(N⁻(L)) < 0` violates the low keep-column dual
inequality `z_Lk` (`colPerm 1`). This holds whatever the signs of the entries: both a negative
upper weight `y(N⁺(L)) < 0` with `y(N⁻(L)) = 0` and the nonnegative pair
`(y(N⁺(L)), y(N⁻(L))) = (0, 1)` fail this column. The sign condition `y ≥ 0` is a separate
requirement. -/
theorem canonical_neg_upper_fails_keep (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ)
    (hneg : y (eR (activeRow 0)) - y (eR (activeRow 1)) < 0) :
    Matrix.mulVec (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ)))) y
        (eC (colPerm 1)) < (buyerFinObj (eC (colPerm 1)) : ℝ) := by
  rw [canonical_mulVec_transpose]
  have h1 := (display_mulVec_transpose (restrictCanonical y)).2.1
  rw [h1]
  have hobj : buyerFinObj (eC (colPerm 1)) = 0 := by
    simp [buyerFinObj, finObjective, objectiveCoeff_colPerm, displayObj]
  rw [hobj, Rat.cast_zero]
  exact hneg

/-- **Dual objective identity.** The canonical `FiniteSynthesisLP` dual objective depends only on
`restrictCanonical y` and equals the 8-row displayed dual objective. -/
theorem canonical_dual_obj (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) :
    dotProduct (fun r => (buyerFinRhs r : ℝ)) y =
      dotProduct (fun i => (displayRhs i : ℝ)) (restrictCanonical y) := by
  rw [dotProduct, ← eR.sum_comp]
  have hterm : ∀ j : Row T1 (Fin 2),
      (buyerFinRhs (eR j) : ℝ) * y (eR j) =
        ((rhs dsicReq (buyerInstance prior) j : ℚ) : ℝ) * y (eR j) := by
    intro j
    simp [buyerFinRhs, finRhs]
  simp_rw [hterm]
  rw [sum_buyerRow_of_inactive_zero _ (fun j hj => by rw [rhs_of_inactive j hj]; simp)]
  simp only [dotProduct, restrictCanonical, rhs_activeRow]

/-- **Structural dual-feasibility equivalence.** A canonical 20-row real vector is dual-feasible
iff its restriction to the 8 active rows is dual-feasible in the displayed LP and all 12 inactive
zero-row multipliers are nonnegative. -/
theorem isCanonicalDualFeasible_iff (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) :
    IsCanonicalDualFeasible y ↔
      IsDisplayDualFeasible (restrictCanonical y) ∧
        ∀ j : Row T1 (Fin 2), activeRowIdx j = none → 0 ≤ y (eR j) := by
  unfold IsCanonicalDualFeasible IsDisplayDualFeasible
  constructor
  · rintro ⟨hy0, hAty⟩
    refine ⟨⟨fun i => hy0 _, fun c => ?_⟩, fun j _ => hy0 _⟩
    have h := hAty (eC (colPerm c))
    rw [canonical_mulVec_transpose] at h
    simpa [buyerFinObj, finObjective, objectiveCoeff_colPerm] using h
  · rintro ⟨⟨hact0, hAty⟩, hinact0⟩
    refine ⟨fun r => ?_, fun c => ?_⟩
    · rw [← eR.apply_symm_apply r]
      cases hidx : activeRowIdx (eR.symm r) with
      | none => exact hinact0 _ hidx
      | some i =>
          rw [eq_activeRow_of_activeRowIdx hidx]
          exact hact0 i
    · have hc : c = eC (colPerm (colPerm.symm (eC.symm c))) := by simp
      have hA := hAty (colPerm.symm (eC.symm c))
      rw [← objectiveCoeff_colPerm, Equiv.apply_symm_apply] at hA
      rw [hc, canonical_mulVec_transpose]
      simpa [buyerFinObj, finObjective] using hA

/-- Zero-extension preserves dual feasibility in both directions. -/
theorem extendToCanonical_isCanonicalDualFeasible_iff (y : Fin 8 → ℝ) :
    IsCanonicalDualFeasible (extendToCanonical y) ↔ IsDisplayDualFeasible y := by
  rw [isCanonicalDualFeasible_iff, restrictCanonical_extendToCanonical]
  refine ⟨fun h => h.1, fun h => ⟨h, fun j hj => ?_⟩⟩
  simp [extendToCanonical, hj]

/-- **Structural optimal-dual equivalence (canonical `FiniteSynthesisLP` ↔ displayed LP + free
nonnegative zero rows).** A canonical 20-row real vector `y` is an optimal dual of the compiled
`FiniteSynthesisLP` two-value buyer LP if and only if its active 8-row restriction is an optimal
dual of the displayed LP and all 12 inactive zero-row multipliers are nonnegative. -/
theorem isCanonicalOptimalDual_iff_display (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) :
    IsCanonicalOptimalDual y ↔
      IsDisplayOptimalDual (restrictCanonical y) ∧
        ∀ j : Row T1 (Fin 2), activeRowIdx j = none → 0 ≤ y (eR j) := by
  unfold IsCanonicalOptimalDual IsDisplayOptimalDual
  rw [isCanonicalDualFeasible_iff]
  constructor
  · rintro ⟨⟨hfeas, hinact⟩, hopt⟩
    refine ⟨⟨hfeas, fun y' hy' => ?_⟩, hinact⟩
    have h := hopt (extendToCanonical y')
      ((extendToCanonical_isCanonicalDualFeasible_iff y').2 hy')
    simpa [canonical_dual_obj, restrictCanonical_extendToCanonical] using h
  · rintro ⟨⟨hfeas, hopt⟩, hinact⟩
    refine ⟨⟨hfeas, hinact⟩, fun y' hy' => ?_⟩
    rw [canonical_dual_obj, canonical_dual_obj]
    exact hopt (restrictCanonical y') ((isCanonicalDualFeasible_iff y').1 hy').1

/-- Zero-extension preserves dual optimality in both directions. -/
theorem extendToCanonical_isCanonicalOptimalDual_iff (y : Fin 8 → ℝ) :
    IsCanonicalOptimalDual (extendToCanonical y) ↔ IsDisplayOptimalDual y := by
  rw [isCanonicalOptimalDual_iff_display, restrictCanonical_extendToCanonical]
  refine ⟨fun h => h.1, fun h => ⟨h, fun j hj => ?_⟩⟩
  simp [extendToCanonical, hj]

/-- **Complete coordinate characterization of all real optimal duals (canonical `FiniteSynthesisLP`
two-value buyer LP).** A real vector `y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ` is an optimal
dual of the canonical compiled LP if and only if:
* every coordinate is nonnegative (including both negative normalization rows and all 12
  identically-zero rows: diagonal DSIC, always-allowed forbidden, disabled BIC, disabled interim
  IR),
* the paired normalization differences satisfy `U_L = 0` and `U_H = 3 / 2`,
* `s := y(IC(H→L))` lies in `[1 / 4, 1 / 2]`,
* `IR(L) = 1 / 2 + s`, `IR(H) = 1 / 2 - s`, and `IC(L→H) = 0`. -/
theorem isCanonicalOptimalDual_iff (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) :
    IsCanonicalOptimalDual y ↔
      (∀ r, 0 ≤ y r) ∧
      y (eR (activeRow 0)) - y (eR (activeRow 1)) = 0 ∧
      y (eR (activeRow 2)) - y (eR (activeRow 3)) = 3 / 2 ∧
      1 / 4 ≤ y (eR (activeRow 6)) ∧
      y (eR (activeRow 6)) ≤ 1 / 2 ∧
      y (eR (activeRow 4)) = 1 / 2 + y (eR (activeRow 6)) ∧
      y (eR (activeRow 5)) = 1 / 2 - y (eR (activeRow 6)) ∧
      y (eR (activeRow 7)) = 0 := by
  rw [isCanonicalOptimalDual_iff_display, isDisplayOptimalDual_iff]
  simp only [restrictCanonical]
  constructor
  · rintro ⟨⟨hact, hUL, hUH, hlo, hhi, h4, h5, h7⟩, hinact⟩
    refine ⟨fun r => ?_, hUL, hUH, hlo, hhi, h4, h5, h7⟩
    rw [← eR.apply_symm_apply r]
    cases hidx : activeRowIdx (eR.symm r) with
    | none => exact hinact _ hidx
    | some i =>
        rw [eq_activeRow_of_activeRowIdx hidx]
        exact hact i
  · rintro ⟨hy0, hUL, hUH, hlo, hhi, h4, h5, h7⟩
    exact ⟨⟨fun i => hy0 _, hUL, hUH, hlo, hhi, h4, h5, h7⟩, fun j _ => hy0 _⟩

/-- **Complete parametric decomposition (canonical `FiniteSynthesisLP` two-value buyer LP).**
A real vector is an optimal dual of the canonical 20-row LP if and only if it has the displayed
form for some
* `s ∈ [1 / 4, 1 / 2]` on `IC(H→L)`,
* nonnegative paired normalization shifts `tL, tH ≥ 0` on `(N⁺(L), N⁻(L))` and `(N⁺(H), N⁻(H))`,
* weight function `z : Row T1 (Fin 2) → ℝ`, nonnegative on the 12 inactive zero rows (diagonal
  DSIC, always-allowed forbidden, disabled BIC, disabled interim IR).

The vector determines `s`, `tL`, `tH` and the twelve inactive values of `z`, which are its own
coordinates on those rows. The values of `z` on the eight active rows are not used, so the witness
`z` itself is not unique. -/
theorem isCanonicalOptimalDual_iff_decomp (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ) :
    IsCanonicalOptimalDual y ↔
      ∃ (s tL tH : ℝ) (z : Row T1 (Fin 2) → ℝ),
        1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧ 0 ≤ tL ∧ 0 ≤ tH ∧
        (∀ j, activeRowIdx j = none → 0 ≤ z j) ∧
        y = fun r => match activeRowIdx (eR.symm r) with
          | some i => (![tL, tL, 3 / 2 + tH, tH, 1 / 2 + s, 1 / 2 - s, s, 0] : Fin 8 → ℝ) i
          | none => z (eR.symm r) := by
  rw [isCanonicalOptimalDual_iff_display, isDisplayOptimalDual_iff_shift]
  constructor
  · rintro ⟨⟨s, tL, tH, hlo, hhi, htL, htH, hact⟩, hinact⟩
    refine ⟨s, tL, tH, fun j => y (eR j), hlo, hhi, htL, htH, hinact, ?_⟩
    funext r
    cases hidx : activeRowIdx (eR.symm r) with
    | none => simp
    | some i =>
        have hr : r = eR (activeRow i) := by
          rw [← eq_activeRow_of_activeRowIdx hidx]
          simp
        have hi := congrFun hact i
        simpa [restrictCanonical, hr] using hi
  · rintro ⟨s, tL, tH, z, hlo, hhi, htL, htH, hz, rfl⟩
    refine ⟨⟨s, tL, tH, hlo, hhi, htL, htH, ?_⟩, fun j hj => ?_⟩
    · funext i
      simp [restrictCanonical, activeRowIdx_activeRow]
    · simpa [hj] using hz j hj

/-- **Exact 1D segment under canonical normalization (`FiniteSynthesisLP`).** When both negative
normalization rows (`N⁻(L)`, `N⁻(H)`) and all 12 inactive zero rows carry weight `0`, the real
optimal duals of the canonical compiled LP are precisely `canonicalDualAt s` for
`s ∈ [1 / 4, 1 / 2]`. -/
theorem isCanonicalOptimalDual_canonical_iff (y : Fin (FinEnum.card (Row T1 (Fin 2))) → ℝ)
    (h1 : y (eR (activeRow 1)) = 0)
    (h3 : y (eR (activeRow 3)) = 0)
    (hz : ∀ j : Row T1 (Fin 2), activeRowIdx j = none → y (eR j) = 0) :
    IsCanonicalOptimalDual y ↔
      ∃ s : ℝ, 1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧ y = canonicalDualAt s := by
  rw [isCanonicalOptimalDual_iff_display, isDisplayOptimalDual_zeroNegNorm_iff _ h1 h3]
  constructor
  · rintro ⟨⟨s, hlo, hhi, hact⟩, -⟩
    refine ⟨s, hlo, hhi, ?_⟩
    funext r
    cases hidx : activeRowIdx (eR.symm r) with
    | none =>
        have hr : r = eR (eR.symm r) := by simp
        rw [hr, hz _ hidx]
        simp [canonicalDualAt, extendToCanonical, hidx]
    | some i =>
        have hr : r = eR (activeRow i) := by
          rw [← eq_activeRow_of_activeRowIdx hidx]
          simp
        have hi := congrFun hact i
        simpa [canonicalDualAt, extendToCanonical, restrictCanonical, hidx, hr] using hi
  · rintro ⟨s, hlo, hhi, rfl⟩
    refine ⟨⟨s, hlo, hhi, restrictCanonical_extendToCanonical _⟩, fun j hj => ?_⟩
    simp [canonicalDualAt, extendToCanonical, hj]

/-- **Exact rational checker characterization (canonical `FiniteSynthesisLP` two-value buyer LP).**
For every rational `s : ℚ`, `checks prior primalThree (canonicalDualAtQ s) 0 = true` holds if and
only if `1 / 4 ≤ s ∧ s ≤ 1 / 2`. -/
theorem canonical_checks_dualAtQ_iff (s : ℚ) :
    checks prior primalThree (canonicalDualAtQ s) 0 = true ↔ 1 / 4 ≤ s ∧ s ≤ 1 / 2 := by
  have h14 : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
  have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have h32 : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
  constructor
  · intro h
    obtain ⟨-, hD, -, hoptD⟩ :=
      RationalLPCertificate.optimal_of_checks_zero _ _ _ _ _ _ _ h
    have hopt : IsCanonicalOptimalDual (canonicalDualAt (s : ℝ)) := by
      rw [← cast_canonicalDualAtQ]
      exact ⟨hD, fun y' hy' => hoptD y' hy'.1 hy'.2⟩
    have hdisp : IsDisplayOptimalDual (displayDualAt (s : ℝ)) :=
      (extendToCanonical_isCanonicalOptimalDual_iff _).1 hopt
    obtain ⟨-, -, -, hlo, hhi, -, -, -⟩ := (isDisplayOptimalDual_iff _).1 hdisp
    simp only [displayDualAt, Matrix.cons_val] at hlo hhi
    rw [← h14] at hlo
    rw [← h12] at hhi
    exact ⟨Rat.cast_le.mp hlo, Rat.cast_le.mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    rw [checks, RationalLPCertificate.checksLPGap_eq_true_iff]
    have hloR : (1 / 4 : ℝ) ≤ (s : ℝ) := h14 ▸ Rat.cast_le.mpr hlo
    have hhiR : (s : ℝ) ≤ 1 / 2 := h12 ▸ Rat.cast_le.mpr hhi
    obtain ⟨hdispF, hdispV⟩ := displayDualAt_feasible hloR hhiR
    have hcanF : IsCanonicalDualFeasible (canonicalDualAt (s : ℝ)) :=
      (extendToCanonical_isCanonicalDualFeasible_iff _).2 hdispF
    have hcanV :
        dotProduct (fun r => (buyerFinRhs r : ℝ)) (canonicalDualAt (s : ℝ)) = 3 / 2 := by
      rw [canonical_dual_obj, canonicalDualAt, restrictCanonical_extendToCanonical]
      exact hdispV
    rw [← cast_canonicalDualAtQ] at hcanF hcanV
    have hpr : (∀ c, 0 ≤ primalThree c) ∧
        ∀ r, Matrix.mulVec buyerFinMatrix primalThree r ≤ buyerFinRhs r := by
      decide +kernel
    have hprObj : dotProduct buyerFinObj primalThree = 3 / 2 := by decide +kernel
    have hyQ : ∀ r, 0 ≤ canonicalDualAtQ s r := fun r => Rat.cast_nonneg.mp (hcanF.1 r)
    have hAtyQ : ∀ c, buyerFinObj c ≤
        Matrix.mulVec (Matrix.transpose buyerFinMatrix) (canonicalDualAtQ s) c := by
      intro c
      have h := hcanF.2 c
      rw [show Matrix.mulVec
          (Matrix.transpose (Matrix.map buyerFinMatrix (fun q : ℚ => (q : ℝ))))
          (fun r => (canonicalDualAtQ s r : ℝ)) c =
          ((Matrix.mulVec (Matrix.transpose buyerFinMatrix) (canonicalDualAtQ s) c : ℚ) : ℝ) by
        rw [← Matrix.transpose_map]
        exact (RingHom.map_mulVec (Rat.castHom ℝ) (Matrix.transpose buyerFinMatrix)
          (canonicalDualAtQ s) c).symm] at h
      exact Rat.cast_le.mp h
    have hvQ : dotProduct buyerFinRhs (canonicalDualAtQ s) = 3 / 2 := by
      have hmap : dotProduct (fun r => (buyerFinRhs r : ℝ)) (fun r => (canonicalDualAtQ s r : ℝ)) =
          ((dotProduct buyerFinRhs (canonicalDualAtQ s) : ℚ) : ℝ) :=
        (RingHom.map_dotProduct (Rat.castHom ℝ) buyerFinRhs (canonicalDualAtQ s)).symm
      rw [hmap, ← h32] at hcanV
      exact Rat.cast_injective hcanV
    have hgap0 : (0 : ℚ) ≤ finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ canonicalDualAtQ s -
        finObjective (buyerInstance prior) eC ⬝ᵥ primalThree := by
      change 0 ≤ buyerFinRhs ⬝ᵥ canonicalDualAtQ s - buyerFinObj ⬝ᵥ primalThree
      rw [hvQ, hprObj]; norm_num
    have hgap1 : finRhs dsicReq (buyerInstance prior) eR ⬝ᵥ canonicalDualAtQ s -
        finObjective (buyerInstance prior) eC ⬝ᵥ primalThree ≤ 0 := by
      change buyerFinRhs ⬝ᵥ canonicalDualAtQ s - buyerFinObj ⬝ᵥ primalThree ≤ 0
      rw [hvQ, hprObj]; norm_num
    exact ⟨hpr.1, hpr.2, hyQ, hAtyQ, hgap0, hgap1⟩

/-- **Certified real mechanism optimality from any rational `s ∈ [1 / 4, 1 / 2]`.** Every rational
dual `canonicalDualAtQ s` with `1 / 4 ≤ s ≤ 1 / 2` certifies via
`FiniteSynthesisLP.optimalRule_of_checks_zero` that posted price `3` maximizes expected revenue at
`3 / 2` over all real feasible DSIC/ex-post-IR rules. -/
theorem canonical_optimalRule_of_dualAtQ {s : ℚ} (hlo : 1 / 4 ≤ s) (hhi : s ≤ 1 / 2) :
    IsOptimalRule dsicReq ((buyerInstance prior).map (Rat.castHom ℝ))
        (ruleQ ![TwoValueBuyer.postedThree.qL, TwoValueBuyer.postedThree.qH])
        (ruleT ![TwoValueBuyer.postedThree.tL, TwoValueBuyer.postedThree.tH]) ∧
      objective ((buyerInstance prior).map (Rat.castHom ℝ))
        (ruleQ ![TwoValueBuyer.postedThree.qL, TwoValueBuyer.postedThree.qH])
        (ruleT ![TwoValueBuyer.postedThree.tL, TwoValueBuyer.postedThree.tH]) = 3 / 2 := by
  have hchk := (canonical_checks_dualAtQ_iff s).2 ⟨hlo, hhi⟩
  obtain ⟨hopt, -⟩ := optimalRule_of_checks_zero dsicReq (buyerInstance prior) eR eC primalThree
    (canonicalDualAtQ s) hchk
  obtain ⟨hQ, hT⟩ := decode_primalThree
  rw [hQ, hT] at hopt
  exact ⟨hopt, by rw [objective_menu, TwoValueBuyer.postedThree_revenue]⟩

end MathlibExt.Economics.TwoValueBuyerDuals
