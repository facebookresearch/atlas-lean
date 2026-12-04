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

For one buyer whose value is `1` (low) or `3` (high) with equal prior `(1 / 2, 1 / 2)` and
outside option `0`, the optimal revenue is `3 / 2`, attained by posting price `3`. This file
characterizes **all** real optimal dual vectors for two exact finite LP formulations of this
instance, without overstating the one-dimensional dual segment to unreduced certificate arrays
that contain extra zero or paired normalization rows:

1. **The 8-row displayed LP** with columns `(z_Ls, z_Lk, z_Hs, z_Hk, t_L⁺, t_L⁻, t_H⁺, t_H⁻)` and
   rows `N⁺(L), N⁻(L), N⁺(H), N⁻(H), IR(L), IR(H), IC(H→L), IC(L→H)`. Because `N⁻ = -N⁺`, dual
   feasibility and objective depend on `(y 0, y 1)` and `(y 2, y 3)` only through the net
   normalization multipliers `U_L = y 0 - y 1` and `U_H = y 2 - y 3`. Every real optimal dual
   satisfies `y ≥ 0`, `U_L = 0`, `U_H = 3 / 2`, `y 6 ∈ [1 / 4, 1 / 2]`, `y 4 = 1 / 2 + y 6`,
   `y 5 = 1 / 2 - y 6`, and `y 7 = 0` (`isDisplayOptimalDual_iff`). Under the zero-negative-row
   choice `y 1 = 0` and `y 3 = 0`, the optimal duals form the exact line segment
   `displayDualAt s` for `s ∈ [1 / 4, 1 / 2]` (`isDisplayOptimalDual_zeroNegNorm_iff`).
2. **The compiled `SingleBuyerLP` formulation** (`values = ![1, 3]`, `prior = ![1 / 2, 1 / 2]`),
   whose 8 rows include two identically zero diagonal incentive rows `IC(L→L)` and `IC(H→H)`.
   Every real optimal dual has `upper(L) = 0`, `upper(H) = 3 / 2`, `IC(H→L) = s ∈ [1 / 4, 1 / 2]`,
   `IR(L) = 1 / 2 + s`, `IR(H) = 1 / 2 - s`, `IC(L→H) = 0`, and arbitrary nonnegative multipliers
   on `IC(L→L)` and `IC(H→H)` (`isSingleBuyerOptimalDual_iff`). Setting those two zero rows to
   `0` yields the exact segment `dualAtR s` for `s ∈ [1 / 4, 1 / 2]`
   (`isSingleBuyerOptimalDual_zeroDiag_iff`).

For both formulations, the exact rational checker accepts `displayDualAtQ s` (respectively
`dualAtQ s`) at gap `0` if and only if `1 / 4 ≤ s ∧ s ≤ 1 / 2`. At `s = 1 / 2`, `dualAtQ (1 / 2)`
equals `TwoValueBuyerCertificate.dualThree` (zero weight on `IR(H)`).

## Main results

* `TwoValueBuyerDuals.isDisplayOptimalDual_iff`: complete real characterization for the 8-row
  displayed LP in terms of `U_L = y 0 - y 1`, `U_H = y 2 - y 3`, and `y ≥ 0`.
* `TwoValueBuyerDuals.isDisplayOptimalDual_iff_shift`: equivalent parametric form as the
  canonical `[1 / 4, 1 / 2]` segment plus the two nonnegative `(N⁺, N⁻)` shift rays.
* `TwoValueBuyerDuals.isDisplayOptimalDual_zeroNegNorm_iff`: exact `[1 / 4, 1 / 2]` segment
  when `N⁻(L)` and `N⁻(H)` carry weight `0`.
* `TwoValueBuyerDuals.display_checks_dualAtQ_iff`: exact rational checker characterization across
  all `s : ℚ` for the 8-row displayed LP.
* `TwoValueBuyerDuals.isSingleBuyerOptimalDual_iff`: complete real characterization for the
  compiled `SingleBuyerLP` two-value instance, explicitly retaining the free nonnegative diagonal
  `0 ≤ 0` multipliers.
* `TwoValueBuyerDuals.isSingleBuyerOptimalDual_zeroDiag_iff`: exact `[1 / 4, 1 / 2]` segment
  when the two diagonal zero rows carry weight `0`.
* `TwoValueBuyerDuals.checks_dualAtQ_iff`: exact rational checker characterization across all
  `s : ℚ` for `SingleBuyerLP.checks`.
* `TwoValueBuyerDuals.projectDisplay_isSingleBuyerOptimalDual`: projection from optimal duals of
  the 8-row displayed LP to zero-diagonal optimal duals of `SingleBuyerLP`.
-/

@[expose] public section

namespace MathlibExt.Economics.TwoValueBuyerDuals

open MathlibExt.Analysis.Convex
open MathlibExt.Economics.TwoValueBuyerCertificate
open MathlibExt.GameTheory.MechanismDesign.SingleBuyerLP

private theorem forall_fin_eight {P : Fin 8 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i
    fin_cases i <;> assumption

private theorem forall_fin_three {P : Fin 3 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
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

/-- Real dual on the zero-`N⁻` segment parameterized by `s = y(IC(H→L))`. -/
noncomputable def displayDualAt (s : ℝ) : Fin 8 → ℝ :=
  ![0, 0, 3 / 2, 0, 1 / 2 + s, 1 / 2 - s, s, 0]

/-- Rational dual on the zero-`N⁻` segment parameterized by `s = y(IC(H→L))`. -/
def displayDualAtQ (s : ℚ) : Fin 8 → ℚ :=
  ![0, 0, 3 / 2, 0, 1 / 2 + s, 1 / 2 - s, s, 0]

/-- Dual feasibility for the real cast of the 8-row displayed LP: `y ≥ 0` and `Aᵀ y ≥ c`. -/
def IsDisplayDualFeasible (y : Fin 8 → ℝ) : Prop :=
  (∀ r, 0 ≤ y r) ∧
    ∀ c, (displayObj c : ℝ) ≤
      Matrix.mulVec (Matrix.transpose (Matrix.map displayMatrix (fun q : ℚ => (q : ℝ)))) y c

/-- Dual optimality for the real cast of the 8-row displayed LP. -/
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

/-- Column-by-column characterization of dual feasibility for the 8-row displayed LP. -/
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

/-- Shifting paired normalization rows `(y 0, y 1)` by `tL ≥ 0` and `(y 2, y 3)` by `tH ≥ 0`
yields further optimal duals in the 8-row displayed LP, showing that the `y 1 = y 3 = 0`
condition is needed to reduce the optimal dual set to the 1D segment `displayDualAt`. -/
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

/-! ### Part 2: The compiled `SingleBuyerLP` two-value instance -/

/-- Real dual vector in `SingleBuyerLP`'s 8-row encoding, parameterized by `s = y(IC(H→L))`,
with zero weights on `upper(L)`, `IC(L→H)`, and both identically zero diagonal rows `IC(L→L)`
and `IC(H→H)`. -/
noncomputable def dualAtR (s : ℝ) : Fin (numRows 2) → ℝ :=
  fun r => match (rowEquiv 2).symm r with
    | .inl 0 => 0
    | .inl 1 => 3 / 2
    | .inr (.inl 0) => 1 / 2 + s
    | .inr (.inl 1) => 1 / 2 - s
    | .inr (.inr (1, 0)) => s
    | .inr (.inr _) => 0

/-- Rational dual vector in `SingleBuyerLP`'s 8-row encoding parameterized by `s = y(IC(H→L))`. -/
def dualAtQ (s : ℚ) : Fin (numRows 2) → ℚ :=
  dualQ ![0, 3 / 2] ![1 / 2 + s, 1 / 2 - s] ![![0, 0], ![s, 0]]

/-- At the upper endpoint `s = 1 / 2`, `dualAtQ` is `TwoValueBuyerCertificate.dualThree`. -/
theorem dualAtQ_half : dualAtQ (1 / 2) = dualThree := by
  funext r
  rw [← (rowEquiv 2).apply_symm_apply r]
  rcases (rowEquiv 2).symm r with j | i | ⟨i, j⟩
  · fin_cases j <;> norm_num [dualAtQ, dualThree, dualQ]
  · fin_cases i <;> norm_num [dualAtQ, dualThree, dualQ]
  · fin_cases i <;> fin_cases j <;> norm_num [dualAtQ, dualThree, dualQ]

/-- Casting `dualAtQ s` to `ℝ` gives `dualAtR (s : ℝ)`. -/
theorem cast_dualAtQ (s : ℚ) :
    (fun r => (dualAtQ s r : ℝ)) = dualAtR (s : ℝ) := by
  funext r
  rw [← (rowEquiv 2).apply_symm_apply r]
  rcases (rowEquiv 2).symm r with j | i | ⟨i, j⟩
  · fin_cases j <;> simp [dualAtQ, dualAtR, dualQ]
  · fin_cases i <;> simp [dualAtQ, dualAtR, dualQ]
  · fin_cases i <;> fin_cases j <;> simp [dualAtQ, dualAtR, dualQ]

/-- Dual feasibility for the real cast of `SingleBuyerLP` at `values = ![1, 3]` and
`prior = ![1 / 2, 1 / 2]`. -/
def IsSingleBuyerDualFeasible (y : Fin (numRows 2) → ℝ) : Prop :=
  (∀ r, 0 ≤ y r) ∧
    ∀ c, (objective prior c : ℝ) ≤
      Matrix.mulVec (Matrix.transpose (Matrix.map (matrix values) (fun q : ℚ => (q : ℝ)))) y c

/-- Dual optimality for the real cast of `SingleBuyerLP` at `values = ![1, 3]` and
`prior = ![1 / 2, 1 / 2]`. -/
def IsSingleBuyerOptimalDual (y : Fin (numRows 2) → ℝ) : Prop :=
  IsSingleBuyerDualFeasible y ∧
    ∀ y', IsSingleBuyerDualFeasible y' →
      dotProduct (fun r => (rhs 2 r : ℝ)) y ≤ dotProduct (fun r => (rhs 2 r : ℝ)) y'

private theorem singleBuyer_dual_obj (y : Fin (numRows 2) → ℝ) :
    dotProduct (fun r => (rhs 2 r : ℝ)) y =
      y (rowEquiv 2 (.inl 0)) + y (rowEquiv 2 (.inl 1)) := by
  rw [dotProduct, ← (rowEquiv 2).sum_comp]
  simp only [rhs, Equiv.symm_apply_apply, rowRhs, Fintype.sum_sum_type, Fin.sum_univ_two,
    Fintype.sum_prod_type, Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, add_zero]

private theorem singleBuyer_mulVec_transpose (y : Fin (numRows 2) → ℝ) :
    let AT := Matrix.transpose (Matrix.map (matrix values) (fun q : ℚ => (q : ℝ)))
    let uL := y (rowEquiv 2 (.inl 0))
    let uH := y (rowEquiv 2 (.inl 1))
    let irL := y (rowEquiv 2 (.inr (.inl 0)))
    let irH := y (rowEquiv 2 (.inr (.inl 1)))
    let icLH := y (rowEquiv 2 (.inr (.inr (0, 1))))
    let icHL := y (rowEquiv 2 (.inr (.inr (1, 0))))
    Matrix.mulVec AT y (colEquiv 2 (0, 0)) = uL - irL + 3 * icHL - icLH ∧
    Matrix.mulVec AT y (colEquiv 2 (0, 1)) = uH - 3 * irH - 3 * icHL + icLH ∧
    Matrix.mulVec AT y (colEquiv 2 (1, 0)) = irL - icHL + icLH ∧
    Matrix.mulVec AT y (colEquiv 2 (2, 0)) = -irL + icHL - icLH ∧
    Matrix.mulVec AT y (colEquiv 2 (1, 1)) = irH + icHL - icLH ∧
    Matrix.mulVec AT y (colEquiv 2 (2, 1)) = -irH - icHL + icLH := by
  dsimp only
  have hsum : ∀ c, Matrix.mulVec
      (Matrix.transpose (Matrix.map (matrix values) (fun q : ℚ => (q : ℝ)))) y c =
      ∑ R : RowLabel 2, (rowCoeff values R ((colEquiv 2).symm c) : ℝ) * y (rowEquiv 2 R) := by
    intro c
    rw [Matrix.mulVec, dotProduct, ← (rowEquiv 2).sum_comp]
    simp only [Matrix.transpose_apply, Matrix.map_apply, matrix, Equiv.symm_apply_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hsum]; simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, rowCoeff, utilityCoeff, values]; norm_num; ring)

/-- Column-by-column characterization of dual feasibility for the compiled `SingleBuyerLP`
two-value instance. Notice that the two diagonal rows `IC(L→L)` and `IC(H→H)` drop out of every
column inequality because they are identically zero rows. -/
theorem isSingleBuyerDualFeasible_iff (y : Fin (numRows 2) → ℝ) :
    IsSingleBuyerDualFeasible y ↔
      (∀ r, 0 ≤ y r) ∧
      0 ≤ y (rowEquiv 2 (.inl 0)) - y (rowEquiv 2 (.inr (.inl 0))) +
        3 * y (rowEquiv 2 (.inr (.inr (1, 0)))) - y (rowEquiv 2 (.inr (.inr (0, 1)))) ∧
      0 ≤ y (rowEquiv 2 (.inl 1)) - 3 * y (rowEquiv 2 (.inr (.inl 1))) -
        3 * y (rowEquiv 2 (.inr (.inr (1, 0)))) + y (rowEquiv 2 (.inr (.inr (0, 1)))) ∧
      y (rowEquiv 2 (.inr (.inl 0))) - y (rowEquiv 2 (.inr (.inr (1, 0)))) +
        y (rowEquiv 2 (.inr (.inr (0, 1)))) = 1 / 2 ∧
      y (rowEquiv 2 (.inr (.inl 1))) + y (rowEquiv 2 (.inr (.inr (1, 0)))) -
        y (rowEquiv 2 (.inr (.inr (0, 1)))) = 1 / 2 := by
  obtain ⟨h00, h01, h10, h20, h11, h21⟩ := singleBuyer_mulVec_transpose y
  unfold IsSingleBuyerDualFeasible
  rw [← (colEquiv 2).forall_congr_right]
  simp only [Prod.forall, forall_fin_three, Fin.forall_fin_two, objective,
    Equiv.symm_apply_apply, objCoeff, prior, h00, h01, h10, h20, h11, h21]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Rat.cast_zero,
    Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg]
  constructor
  · rintro ⟨hy, ⟨c00, c01⟩, ⟨c10, c11⟩, ⟨c20, c21⟩⟩
    exact ⟨hy, c00, c01, by linarith, by linarith⟩
  · rintro ⟨hy, c00, c01, eL, eH⟩
    exact ⟨hy, ⟨c00, c01⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every dual-feasible vector of the compiled `SingleBuyerLP` two-value instance has dual value
at least `3 / 2`. -/
theorem singleBuyer_dual_value_ge {y : Fin (numRows 2) → ℝ} (hy : IsSingleBuyerDualFeasible y) :
    3 / 2 ≤ dotProduct (fun r => (rhs 2 r : ℝ)) y := by
  obtain ⟨-, -, -, hoptD⟩ := RationalLPCertificate.optimal_of_checks_zero _ _ _ _ _ _ _
    certificate_accepted
  have hle := hoptD y hy.1 hy.2
  rw [revenue_le_of_certificate.2.2.1] at hle
  exact hle

/-- A vector is an optimal dual of the compiled `SingleBuyerLP` two-value instance iff it is
dual-feasible and attains `3 / 2`. -/
theorem isSingleBuyerOptimalDual_iff_value_eq (y : Fin (numRows 2) → ℝ) :
    IsSingleBuyerOptimalDual y ↔
      IsSingleBuyerDualFeasible y ∧ dotProduct (fun r => (rhs 2 r : ℝ)) y = 3 / 2 := by
  constructor
  · rintro ⟨hy, hopt⟩
    have hge := singleBuyer_dual_value_ge hy
    obtain ⟨-, hD, -, -⟩ := RationalLPCertificate.optimal_of_checks_zero _ _ _ _ _ _ _
      certificate_accepted
    have hle := hopt _ hD
    rw [revenue_le_of_certificate.2.2.1] at hle
    exact ⟨hy, le_antisymm hle hge⟩
  · rintro ⟨hy, hv⟩
    exact ⟨hy, fun y' hy' => hv.le.trans (singleBuyer_dual_value_ge hy')⟩

/-- **Complete real optimal-dual characterization (`SingleBuyerLP` two-value instance).**
In the compiled 8-row `SingleBuyerLP` array for `values = ![1, 3]` and `prior = ![1 / 2, 1 / 2]`,
a real vector `y` is an optimal dual if and only if:
* `upper(L) = 0` and `upper(H) = 3 / 2`,
* `s := y(IC(H→L))` lies in `[1 / 4, 1 / 2]`,
* `IR(L) = 1 / 2 + s`, `IR(H) = 1 / 2 - s`, and `IC(L→H) = 0`,
* the two identically zero diagonal rows `IC(L→L)` and `IC(H→H)` carry arbitrary nonnegative
  multipliers. -/
theorem isSingleBuyerOptimalDual_iff (y : Fin (numRows 2) → ℝ) :
    IsSingleBuyerOptimalDual y ↔
      y (rowEquiv 2 (.inl 0)) = 0 ∧
      y (rowEquiv 2 (.inl 1)) = 3 / 2 ∧
      1 / 4 ≤ y (rowEquiv 2 (.inr (.inr (1, 0)))) ∧
      y (rowEquiv 2 (.inr (.inr (1, 0)))) ≤ 1 / 2 ∧
      y (rowEquiv 2 (.inr (.inl 0))) = 1 / 2 + y (rowEquiv 2 (.inr (.inr (1, 0)))) ∧
      y (rowEquiv 2 (.inr (.inl 1))) = 1 / 2 - y (rowEquiv 2 (.inr (.inr (1, 0)))) ∧
      y (rowEquiv 2 (.inr (.inr (0, 1)))) = 0 ∧
      0 ≤ y (rowEquiv 2 (.inr (.inr (0, 0)))) ∧
      0 ≤ y (rowEquiv 2 (.inr (.inr (1, 1)))) := by
  rw [isSingleBuyerOptimalDual_iff_value_eq, isSingleBuyerDualFeasible_iff, singleBuyer_dual_obj]
  constructor
  · rintro ⟨⟨hy, c0, c1, eL, eH⟩, hval⟩
    have huL0 : 0 ≤ y (rowEquiv 2 (.inl 0)) := hy _
    have hirH0 : 0 ≤ y (rowEquiv 2 (.inr (.inl 1))) := hy _
    have hicLH0 : 0 ≤ y (rowEquiv 2 (.inr (.inr (0, 1)))) := hy _
    have huH_ge : 3 / 2 + 2 * y (rowEquiv 2 (.inr (.inr (0, 1)))) ≤ y (rowEquiv 2 (.inl 1)) := by
      linarith
    have huL : y (rowEquiv 2 (.inl 0)) = 0 := by linarith
    have hicLH : y (rowEquiv 2 (.inr (.inr (0, 1)))) = 0 := by linarith
    have huH : y (rowEquiv 2 (.inl 1)) = 3 / 2 := by linarith
    have hirL : y (rowEquiv 2 (.inr (.inl 0))) = 1 / 2 + y (rowEquiv 2 (.inr (.inr (1, 0)))) := by
      linarith
    have hirH : y (rowEquiv 2 (.inr (.inl 1))) = 1 / 2 - y (rowEquiv 2 (.inr (.inr (1, 0)))) := by
      linarith
    have hlo : 1 / 4 ≤ y (rowEquiv 2 (.inr (.inr (1, 0)))) := by linarith
    have hhi : y (rowEquiv 2 (.inr (.inr (1, 0)))) ≤ 1 / 2 := by linarith
    exact ⟨huL, huH, hlo, hhi, hirL, hirH, hicLH, hy _, hy _⟩
  · rintro ⟨huL, huH, hlo, hhi, hirL, hirH, hicLH, hd0, hd1⟩
    have hy : ∀ r, 0 ≤ y r := by
      rw [← (rowEquiv 2).forall_congr_right]
      simp only [Sum.forall, Prod.forall, Fin.forall_fin_two]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨hd0, by linarith⟩, ⟨by linarith, hd1⟩⟩
    refine ⟨⟨hy, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> linarith

/-- **Exact line segment under zero diagonal rows (`SingleBuyerLP`).** When the two identically
zero diagonal incentive rows `IC(L→L)` and `IC(H→H)` carry weight `0`, the optimal duals of the
compiled two-value instance are precisely `dualAtR s` for `s ∈ [1 / 4, 1 / 2]`. -/
theorem isSingleBuyerOptimalDual_zeroDiag_iff (y : Fin (numRows 2) → ℝ)
    (h00 : y (rowEquiv 2 (.inr (.inr (0, 0)))) = 0)
    (h11 : y (rowEquiv 2 (.inr (.inr (1, 1)))) = 0) :
    IsSingleBuyerOptimalDual y ↔ ∃ s : ℝ, 1 / 4 ≤ s ∧ s ≤ 1 / 2 ∧ y = dualAtR s := by
  rw [isSingleBuyerOptimalDual_iff]
  constructor
  · rintro ⟨huL, huH, hlo, hhi, hirL, hirH, hicLH, -, -⟩
    refine ⟨y (rowEquiv 2 (.inr (.inr (1, 0)))), hlo, hhi, ?_⟩
    funext r
    rw [← (rowEquiv 2).apply_symm_apply r]
    rcases (rowEquiv 2).symm r with j | i | ⟨i, j⟩
    · fin_cases j <;> simp [dualAtR, huL, huH]
    · fin_cases i <;> simp [dualAtR, hirL, hirH]
    · fin_cases i <;> fin_cases j <;> simp [dualAtR, h00, hicLH, h11]
  · rintro ⟨s, hlo, hhi, rfl⟩
    simp only [dualAtR, Equiv.symm_apply_apply]
    exact ⟨trivial, trivial, hlo, hhi, trivial, trivial, trivial, le_rfl, le_rfl⟩

/-- Adding arbitrary nonnegative weights `d0, d1 ≥ 0` on the two identically zero diagonal rows
`IC(L→L)` and `IC(H→H)` keeps the dual optimal in the unreduced 8-row `SingleBuyerLP` array. -/
theorem singleBuyer_diag_optimal {s d0 d1 : ℝ} (hlo : 1 / 4 ≤ s) (hhi : s ≤ 1 / 2)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) :
    IsSingleBuyerOptimalDual (fun r => match (rowEquiv 2).symm r with
      | .inl 0 => 0
      | .inl 1 => 3 / 2
      | .inr (.inl 0) => 1 / 2 + s
      | .inr (.inl 1) => 1 / 2 - s
      | .inr (.inr (0, 0)) => d0
      | .inr (.inr (1, 0)) => s
      | .inr (.inr (1, 1)) => d1
      | .inr (.inr (0, 1)) => 0) := by
  rw [isSingleBuyerOptimalDual_iff]
  simp only [Equiv.symm_apply_apply]
  exact ⟨trivial, trivial, hlo, hhi, trivial, trivial, trivial, hd0, hd1⟩

/-- **Exact rational checker characterization (`SingleBuyerLP`).** For every rational `s : ℚ`,
`SingleBuyerLP.checks values prior primalThree (dualAtQ s) 0 = true` holds if and only if
`1 / 4 ≤ s ∧ s ≤ 1 / 2`. -/
theorem checks_dualAtQ_iff (s : ℚ) :
    checks values prior primalThree (dualAtQ s) 0 = true ↔ 1 / 4 ≤ s ∧ s ≤ 1 / 2 := by
  have h14 : ((1 / 4 : ℚ) : ℝ) = 1 / 4 := by norm_num
  have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have h32 : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
  constructor
  · intro h
    obtain ⟨-, hD, -, hoptD⟩ :=
      RationalLPCertificate.optimal_of_checks_zero _ _ _ _ _ _ _ h
    have hopt : IsSingleBuyerOptimalDual (dualAtR (s : ℝ)) := by
      rw [← cast_dualAtQ]
      exact ⟨hD, fun y' hy' => hoptD y' hy'.1 hy'.2⟩
    have hzero : ∀ b : Fin 2, dualAtR (s : ℝ) (rowEquiv 2 (.inr (.inr (b, b)))) = 0 := by
      intro b; fin_cases b <;> simp [dualAtR]
    obtain ⟨s', hlo, hhi, heq⟩ :=
      (isSingleBuyerOptimalDual_zeroDiag_iff _ (hzero 0) (hzero 1)).1 hopt
    have hs : (s : ℝ) = s' := by
      have := congrFun heq (rowEquiv 2 (.inr (.inr (1, 0))))
      simpa [dualAtR] using this
    subst hs
    rw [← h14] at hlo
    rw [← h12] at hhi
    exact ⟨Rat.cast_le.mp hlo, Rat.cast_le.mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    rw [checks, RationalLPCertificate.checksLPGap_eq_true_iff]
    have hloR : (1 / 4 : ℝ) ≤ (s : ℝ) := h14 ▸ Rat.cast_le.mpr hlo
    have hhiR : (s : ℝ) ≤ 1 / 2 := h12 ▸ Rat.cast_le.mpr hhi
    have hopt : IsSingleBuyerOptimalDual (dualAtR (s : ℝ)) :=
      (isSingleBuyerOptimalDual_zeroDiag_iff _ (by simp [dualAtR]) (by simp [dualAtR])).2
        ⟨(s : ℝ), hloR, hhiR, rfl⟩
    rw [← cast_dualAtQ] at hopt
    obtain ⟨⟨hyR, hAtyR⟩, hvR⟩ := (isSingleBuyerOptimalDual_iff_value_eq _).1 hopt
    have hpr : (∀ c, 0 ≤ primalThree c) ∧
        ∀ r, Matrix.mulVec (matrix values) primalThree r ≤ rhs 2 r := by
      decide +kernel
    have hprObj : dotProduct (objective prior) primalThree = 3 / 2 := by decide +kernel
    have hyQ : ∀ r, 0 ≤ dualAtQ s r := fun r => Rat.cast_nonneg.mp (hyR r)
    have hAtyQ : ∀ c, objective prior c ≤
        Matrix.mulVec (Matrix.transpose (matrix values)) (dualAtQ s) c := by
      intro c
      have h := hAtyR c
      rw [show Matrix.mulVec
          (Matrix.transpose (Matrix.map (matrix values) (fun q : ℚ => (q : ℝ))))
          (fun r => (dualAtQ s r : ℝ)) c =
          ((Matrix.mulVec (Matrix.transpose (matrix values)) (dualAtQ s) c : ℚ) : ℝ) by
        rw [← Matrix.transpose_map]
        exact (RingHom.map_mulVec (Rat.castHom ℝ) (Matrix.transpose (matrix values))
          (dualAtQ s) c).symm] at h
      exact Rat.cast_le.mp h
    have hvQ : dotProduct (rhs 2) (dualAtQ s) = 3 / 2 := by
      rw [show dotProduct (fun r => (rhs 2 r : ℝ)) (fun r => (dualAtQ s r : ℝ)) =
          ((dotProduct (rhs 2) (dualAtQ s) : ℚ) : ℝ) from
        (RingHom.map_dotProduct (Rat.castHom ℝ) (rhs 2) (dualAtQ s)).symm, ← h32] at hvR
      exact Rat.cast_injective hvR
    exact ⟨hpr.1, hpr.2, hyQ, hAtyQ, by rw [hvQ, hprObj]; norm_num, by rw [hvQ, hprObj]; norm_num⟩

/-! ### Part 3: Projection from the 8-row displayed LP to `SingleBuyerLP` -/

/-- Project a dual vector of the 8-row displayed LP to `SingleBuyerLP`'s 8-row space by setting
`upper(L) = y 0 - y 1`, `upper(H) = y 2 - y 3`, copying `(IR(L), IR(H), IC(H→L), IC(L→H))`, and
putting `0` on the two diagonal zero rows `IC(L→L)` and `IC(H→H)`. -/
noncomputable def projectDisplay (y : Fin 8 → ℝ) : Fin (numRows 2) → ℝ :=
  fun r => match (rowEquiv 2).symm r with
    | .inl 0 => y 0 - y 1
    | .inl 1 => y 2 - y 3
    | .inr (.inl 0) => y 4
    | .inr (.inl 1) => y 5
    | .inr (.inr (1, 0)) => y 6
    | .inr (.inr (0, 1)) => y 7
    | .inr (.inr _) => 0

/-- Projecting the zero-`N⁻` displayed segment yields the zero-diagonal `SingleBuyerLP`
segment. -/
theorem projectDisplay_displayDualAt (s : ℝ) :
    projectDisplay (displayDualAt s) = dualAtR s := by
  funext r
  rw [← (rowEquiv 2).apply_symm_apply r]
  rcases (rowEquiv 2).symm r with j | i | ⟨i, j⟩
  · fin_cases j <;> simp [projectDisplay, displayDualAt, dualAtR]
  · fin_cases i <;> simp [projectDisplay, displayDualAt, dualAtR]
  · fin_cases i <;> fin_cases j <;> simp [projectDisplay, displayDualAt, dualAtR]

/-- Every real optimal dual of the 8-row displayed LP projects to a zero-diagonal optimal dual of
the compiled `SingleBuyerLP` two-value instance. -/
theorem projectDisplay_isSingleBuyerOptimalDual {y : Fin 8 → ℝ} (hy : IsDisplayOptimalDual y) :
    IsSingleBuyerOptimalDual (projectDisplay y) := by
  rw [isDisplayOptimalDual_iff] at hy
  obtain ⟨-, hUL, hUH, hlo, hhi, hy4, hy5, hy7⟩ := hy
  rw [isSingleBuyerOptimalDual_iff]
  simp only [projectDisplay, Equiv.symm_apply_apply]
  exact ⟨hUL, hUH, hlo, hhi, hy4, hy5, hy7, le_rfl, le_rfl⟩

end MathlibExt.Economics.TwoValueBuyerDuals
