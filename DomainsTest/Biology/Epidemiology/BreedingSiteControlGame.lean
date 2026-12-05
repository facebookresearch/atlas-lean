/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BreedingSiteControlGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Tests for the breeding-site control game, computed from the definitions.

`hopfParams` (`r = 1/2`, `b = 10`, `νL = μL = 1/4`, `μA = 1/2`, `Kmax = 3`, `Kmin = 1`, `k = 48`,
`rc = 3/10`, `rd = 1`, `m = 1/3`) has `N = 5`, `α = 1/6`, `B = 8/15`, `C = 7/100`,
`B² - 4 C = 1/225`, and `rc / rd = 3/10 = (B + √(B² - 4 C)) / 2` is a Hopf point: `E05` is
`(9/5, 9/10, 3/8)` and its eigenvalues are `-3` and `±i`, so `ω = 1`. With `k = 5` instead,
`B² < 4 C` and `E05` is linearly stable; with `rc = 7/20` instead, `rc / rd` lies between the larger
root `3/10` of `f` and `α Kmax (1 - 1/N) = 2/5`, and `E05` is linearly stable. Other parameter sets
exercise the boundary equilibria and show that the `E03` and Hopf clauses need `N > 1`. -/

open Polynomial Real

namespace DomainsTest.Biology.Epidemiology.BreedingSiteControlGame

open Domains.Biology.Epidemiology.BreedingSiteControlGame
open MathlibExt.Biology.Dynamics.Repressilator (linCharpoly HopfBifurcationTheorem)

/-! ### A Hopf point -/

/-- Admissible parameters at a Hopf point (see the module docstring). -/
noncomputable def hopfParams : Params where
  r := 1 / 2
  b := 10
  νL := 1 / 4
  μL := 1 / 4
  μA := 1 / 2
  Kmax := 3
  Kmin := 1
  k := 48
  rc := 3 / 10
  rd := 1
  m := 1 / 3

/-- `hopfParams` is admissible: the hypotheses of `Params.Admissible` are satisfiable. -/
lemma hopfParams_admissible : hopfParams.Admissible := by
  constructor <;> norm_num [hopfParams]

lemma offspringNumber_hopfParams : offspringNumber hopfParams = 5 := by
  norm_num [offspringNumber, hopfParams]

lemma alpha_hopfParams : alpha hopfParams = 1 / 6 := by
  norm_num [alpha, hopfParams]

lemma quadraticB_hopfParams : quadraticB hopfParams = 8 / 15 := by
  rw [quadraticB, alpha_hopfParams, offspringNumber_hopfParams]
  norm_num [hopfParams]

lemma quadraticC_hopfParams : quadraticC hopfParams = 7 / 100 := by
  rw [quadraticC, alpha_hopfParams, offspringNumber_hopfParams]
  norm_num [hopfParams]

lemma sqrt_disc_hopfParams :
    √(quadraticB hopfParams ^ 2 - 4 * quadraticC hopfParams) = 1 / 15 := by
  rw [quadraticB_hopfParams, quadraticC_hopfParams,
    show (8 / 15 : ℝ) ^ 2 - 4 * (7 / 100) = (1 / 15) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The partial-engagement state of `hopfParams` is `(9/5, 9/10, 3/8)`. -/
lemma interiorEquilibrium_hopfParams :
    interiorEquilibrium hopfParams = ![9 / 5, 9 / 10, 3 / 8] := by
  rw [interiorEquilibrium, offspringNumber_hopfParams]
  funext i
  fin_cases i <;> norm_num [hopfParams]

/-- It is an equilibrium, by direct computation. -/
example : vectorField hopfParams ![9 / 5, 9 / 10, 3 / 8] = 0 := by
  rw [vectorField_eq_zero_iff]
  norm_num [hopfParams, carryingCapacity]

/-- The field is not identically zero: at `(1, 1, 1/2)` it is `(2, -1/4, 2/5)`. -/
example : vectorField hopfParams ![1, 1, 1 / 2] = ![2, -1 / 4, 2 / 5] := by
  funext i
  fin_cases i <;> norm_num [vectorField, hopfParams, carryingCapacity]

/-- The carrying capacity runs from `Kmax = 3` at `w = 0` to `Kmin = 1` at `w = 1`. -/
example : carryingCapacity hopfParams 0 = 3 ∧ carryingCapacity hopfParams 1 = 1 := by
  norm_num [carryingCapacity, hopfParams]

/-- The Jacobian entry `∂w'/∂A_v = k w (1 - w) rd m` at `E05` is `48 · 3/8 · 5/8 · 1/3 = 15/4`. -/
example : jacobian hopfParams ![9 / 5, 9 / 10, 3 / 8] 2 1 = 15 / 4 := by
  norm_num [jacobian, hopfParams]

/-- `rc / rd = 3/10` is the Hopf point `α (Kmax + Kmin)/2 (1 - 1/N) + √(B² - 4 C)/2`. -/
lemma hopf_point_hopfParams :
    hopfParams.rc / hopfParams.rd =
      alpha hopfParams * (hopfParams.Kmax + hopfParams.Kmin) / 2 *
          (1 - 1 / offspringNumber hopfParams) +
        √(quadraticB hopfParams ^ 2 - 4 * quadraticC hopfParams) / 2 := by
  rw [sqrt_disc_hopfParams, alpha_hopfParams, offspringNumber_hopfParams]
  norm_num [hopfParams]

lemma omega_hopfParams :
    √(hopfParams.r * hopfParams.b * hopfParams.νL * (1 - 1 / offspringNumber hopfParams)) = 1 := by
  rw [offspringNumber_hopfParams]
  norm_num [hopfParams]

lemma a₂_hopfParams :
    hopfParams.r * hopfParams.b * hopfParams.νL * (1 - 1 / offspringNumber hopfParams) /
      hopfParams.μA + (hopfParams.νL + hopfParams.μL + hopfParams.μA) = 3 := by
  rw [offspringNumber_hopfParams]
  norm_num [hopfParams]

/-- The hypotheses `N > 1` and `B² > 4 C` of the Hopf clause hold for `hopfParams`. -/
lemma hopf_hyps_hopfParams : 1 < offspringNumber hopfParams ∧
    4 * quadraticC hopfParams < quadraticB hopfParams ^ 2 := by
  rw [offspringNumber_hopfParams, quadraticB_hopfParams, quadraticC_hopfParams]
  norm_num

/-- **Non-vacuity of the Hopf clause.** At the Hopf point the eigenvalues of the linearization at
`E05` are exactly `-3`, `i` and `-i`. -/
example : ∀ z : ℂ,
    (linCharpoly (vectorField hopfParams) (interiorEquilibrium hopfParams)).IsRoot z ↔
      z = -3 ∨ z = Complex.I ∨ z = -Complex.I := by
  obtain ⟨-, -, hroots, -⟩ := (hopf_oscillations hopfParams hopfParams_admissible).2.2.2.2.2.2.2
    hopf_hyps_hopfParams.1 hopf_hyps_hopfParams.2 (Or.inl hopf_point_hopfParams)
  intro z
  rw [hroots z, omega_hopfParams, a₂_hopfParams]
  norm_num

/-- The eigenvalue `i` is simple. -/
example : (linCharpoly (vectorField hopfParams) (interiorEquilibrium hopfParams)).rootMultiplicity
    Complex.I = 1 := by
  obtain ⟨-, -, -, hmult, -⟩ := (hopf_oscillations hopfParams hopfParams_admissible).2.2.2.2.2.2.2
    hopf_hyps_hopfParams.1 hopf_hyps_hopfParams.2 (Or.inl hopf_point_hopfParams)
  rw [omega_hopfParams] at hmult
  simpa using hmult

/-- Along the imitation rate, a curve of eigenvalues of the linearization at `E05` passes through
`i` at `k = 48` and crosses the imaginary axis there with positive speed. -/
example : ∃ (lam : ℝ → ℂ) (lam' : ℂ),
    (∀ᶠ κ in nhds (48 : ℝ), (linCharpoly (vectorField { hopfParams with k := κ })
      (interiorEquilibrium hopfParams)).IsRoot (lam κ)) ∧
    lam 48 = Complex.I ∧ HasDerivAt lam lam' 48 ∧ 0 < lam'.re := by
  obtain ⟨-, -, -, -, ⟨lam, lam', hroot, h0, hd, hre⟩, -⟩ :=
    (hopf_oscillations hopfParams hopfParams_admissible).2.2.2.2.2.2.2
      hopf_hyps_hopfParams.1 hopf_hyps_hopfParams.2 (Or.inl hopf_point_hopfParams)
  have hk : hopfParams.k = 48 := rfl
  rw [omega_hopfParams, hk] at h0
  rw [hk] at hd hroot
  exact ⟨lam, lam', hroot, by simpa using h0, hd, hre⟩

/-- **Periodic orbits from the Hopf theorem.** Assuming `HopfBifurcationTheorem 3`, there are an
imitation rate in `(47, 49)` and a periodic solution with period within `1` of `2π` that stays
within `1/10` of `E05`, in the region `L_v, A_v > 0`, `0 < w < 1`, and along which `A_v` and `w`
vary. -/
example (hH : HopfBifurcationTheorem 3) : ∃ κ T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |κ - 48| < 1 ∧
    0 < T ∧ |T - 2 * π| < 1 ∧
    IsIntegralCurve γ (fun _ y => vectorField { hopfParams with k := κ } y) ∧
    (∀ t, γ (t + T) = γ t) ∧ (∃ t, γ t 1 ≠ γ 0 1) ∧ (∃ t, γ t 2 ≠ γ 0 2) ∧
    ∀ t, dist (γ t) ![9 / 5, 9 / 10, 3 / 8] < 1 / 10 ∧ 0 < γ t 0 ∧ 0 < γ t 1 ∧ 0 < γ t 2 ∧
      γ t 2 < 1 := by
  obtain ⟨-, -, -, -, -, -, hper⟩ :=
    (hopf_oscillations hopfParams hopfParams_admissible).2.2.2.2.2.2.2
      hopf_hyps_hopfParams.1 hopf_hyps_hopfParams.2 (Or.inl hopf_point_hopfParams)
  obtain ⟨κ, T, γ, hκ, hT, hTε, hγ, hp, hA, hw, hdist⟩ := (hper hH).1 (1 / 10) (by norm_num)
  rw [omega_hopfParams, div_one] at hTε
  refine ⟨κ, T, γ, hκ.trans (by norm_num), hT, hTε.trans (by norm_num), hγ, hp, hA, hw,
    fun t => ?_⟩
  obtain ⟨hd, h0, h1, h2, h3⟩ := hdist t
  rw [interiorEquilibrium_hopfParams] at hd
  exact ⟨hd, h0, h1, h2, h3⟩

/-! ### A stable partial-engagement equilibrium -/

/-- `hopfParams` with the imitation rate `k = 5`. -/
noncomputable def stableParams : Params := { hopfParams with k := 5 }

lemma stableParams_admissible : stableParams.Admissible :=
  hopfParams_admissible.with_k (by norm_num)

/-- With `k = 5`, `C = 16/75` and `B² - 4 C = -128/225 < 0`, and `rc / rd = 3/10` lies in
`(α Kmin (1 - 1/N), α Kmax (1 - 1/N)) = (2/15, 2/5)`, so `E05` is linearly stable. -/
example : IsLinearlyStable stableParams (interiorEquilibrium stableParams) := by
  have hN : offspringNumber stableParams = 5 := offspringNumber_hopfParams
  have hα : alpha stableParams = 1 / 6 := alpha_hopfParams
  have hB : quadraticB stableParams = 8 / 15 := quadraticB_hopfParams
  have hC : quadraticC stableParams = 16 / 75 := by
    rw [quadraticC, hα, hN]
    norm_num [stableParams, hopfParams]
  refine (hopf_oscillations stableParams stableParams_admissible).2.2.2.2.2.1 ?_ ?_ ?_
  · rw [hB, hC]; norm_num
  · rw [hα, hN]; norm_num [stableParams, hopfParams]
  · rw [hα, hN]; norm_num [stableParams, hopfParams]

/-! ### The sign clause and the `B² ≥ 4 C` clause -/

/-- For `stableParams`, `f(3/10) = (3/10)² - (8/15)(3/10) + 16/75 = 43/300 > 0`, so by the sign
clause the Routh–Hurwitz quantity `a₂ a₁ - a₀` at `E05` is positive. -/
example : let χ := (LinearMap.toMatrix' (fderiv ℝ (vectorField stableParams)
      (interiorEquilibrium stableParams) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)).charpoly
    0 < χ.coeff 2 * χ.coeff 1 - χ.coeff 0 := by
  have hN : offspringNumber stableParams = 5 := offspringNumber_hopfParams
  have hα : alpha stableParams = 1 / 6 := alpha_hopfParams
  have hB : quadraticB stableParams = 8 / 15 := quadraticB_hopfParams
  have hC : quadraticC stableParams = 16 / 75 := by
    rw [quadraticC, hα, hN]
    norm_num [stableParams, hopfParams]
  have h := (hopf_oscillations stableParams stableParams_admissible).2.2.2.2.1
    (by rw [hN]; norm_num)
  intro χ
  have hf : (stableParams.rc / stableParams.rd) ^ 2 -
      quadraticB stableParams * (stableParams.rc / stableParams.rd) + quadraticC stableParams =
        43 / 300 := by
    rw [hB, hC]
    norm_num [stableParams, hopfParams]
  rw [hf, sign_pos (by norm_num : (0 : ℝ) < 43 / 300)] at h
  exact sign_eq_one_iff.1 h

/-- At the Hopf point of `hopfParams`, `f(3/10) = 0`, so by the sign clause `a₂ a₁ = a₀` at
`E05`. -/
example : let χ := (LinearMap.toMatrix' (fderiv ℝ (vectorField hopfParams)
      (interiorEquilibrium hopfParams) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)).charpoly
    χ.coeff 2 * χ.coeff 1 = χ.coeff 0 := by
  have h := (hopf_oscillations hopfParams hopfParams_admissible).2.2.2.2.1
    (by rw [offspringNumber_hopfParams]; norm_num)
  intro χ
  have hf : (hopfParams.rc / hopfParams.rd) ^ 2 -
      quadraticB hopfParams * (hopfParams.rc / hopfParams.rd) + quadraticC hopfParams = 0 := by
    rw [quadraticB_hopfParams, quadraticC_hopfParams]
    norm_num [hopfParams]
  rw [hf, sign_zero] at h
  exact sub_eq_zero.1 (sign_eq_zero_iff.1 h)

/-- `hopfParams` with the cost of control `rc = 7/20`. -/
noncomputable def costParams : Params := { hopfParams with rc := 7 / 20 }

lemma costParams_admissible : costParams.Admissible :=
  hopfParams_admissible.with_rc (by norm_num)

/-- For `costParams`, `B² - 4 C = 1/225`, and by the `B² ≥ 4 C` clause the roots of `f` are
`x₁ = 7/30` and `x₂ = 3/10`. -/
example : quadraticB costParams ^ 2 - 4 * quadraticC costParams = 1 / 225 ∧
    ∀ y : ℝ, y ^ 2 - quadraticB costParams * y + quadraticC costParams = 0 ↔
      y = 7 / 30 ∨ y = 3 / 10 := by
  have hB : quadraticB costParams = 8 / 15 := quadraticB_hopfParams
  have hC : quadraticC costParams = 7 / 100 := quadraticC_hopfParams
  have hsq : √(quadraticB costParams ^ 2 - 4 * quadraticC costParams) = 1 / 15 :=
    sqrt_disc_hopfParams
  obtain ⟨hroots, -, -⟩ :=
    (hopf_oscillations costParams costParams_admissible).2.2.2.2.2.2.1 (by rw [hB, hC]; norm_num)
  refine ⟨by rw [hB, hC]; norm_num, fun y => ?_⟩
  rw [hroots y, hsq, hB]
  norm_num

/-- For `costParams`, `rc / rd = 7/20` lies in `(x₂, α Kmax (1 - 1/N)) = (3/10, 2/5)`, so by the
`B² ≥ 4 C` clause `E05` is linearly stable. -/
example : IsLinearlyStable costParams (interiorEquilibrium costParams) := by
  have hN : offspringNumber costParams = 5 := offspringNumber_hopfParams
  have hα : alpha costParams = 1 / 6 := alpha_hopfParams
  have hB : quadraticB costParams = 8 / 15 := quadraticB_hopfParams
  have hC : quadraticC costParams = 7 / 100 := quadraticC_hopfParams
  have hsq : √(quadraticB costParams ^ 2 - 4 * quadraticC costParams) = 1 / 15 :=
    sqrt_disc_hopfParams
  obtain ⟨-, -, hstab⟩ :=
    (hopf_oscillations costParams costParams_admissible).2.2.2.2.2.2.1 (by rw [hB, hC]; norm_num)
  refine hstab (Or.inr ⟨?_, ?_⟩)
  · rw [hsq, hB]; norm_num [costParams, hopfParams]
  · rw [hα, hN]; norm_num [costParams, hopfParams]

/-! ### The boundary equilibria -/

/-- With `b = 1`, `N = 1/2 < 1` and the mosquito-free state without control is linearly stable. -/
example : IsLinearlyStable { hopfParams with b := 1 } ![0, 0, 0] := by
  have hp : ({ hopfParams with b := 1 } : Params).Admissible := by
    constructor <;> norm_num [hopfParams]
  refine (hopf_oscillations _ hp).1.2.2.2.2.2.2.1 ?_
  norm_num [offspringNumber, hopfParams]

/-- For `hopfParams` (`N = 5 > 1`) the mosquito-free state without control is linearly unstable,
and so is the mosquito-free state with full control. -/
example : IsLinearlyUnstable hopfParams ![0, 0, 0] ∧ IsLinearlyUnstable hopfParams ![0, 0, 1] := by
  have h := (hopf_oscillations hopfParams hopfParams_admissible).1
  exact ⟨h.2.2.2.2.2.2.2.1 (by rw [offspringNumber_hopfParams]; norm_num), h.2.2.2.2.2.2.2.2.1⟩

/-- With `rc = 1/2 > α Kmax (1 - 1/N) = 2/5`, `E03` is linearly stable. -/
example : IsLinearlyStable { hopfParams with rc := 1 / 2 }
    (mosquitoEquilibrium { hopfParams with rc := 1 / 2 } 3 0) := by
  have hp : ({ hopfParams with rc := 1 / 2 } : Params).Admissible :=
    hopfParams_admissible.with_rc (by norm_num)
  have hN : offspringNumber { hopfParams with rc := 1 / 2 } = 5 := offspringNumber_hopfParams
  have hα : alpha { hopfParams with rc := 1 / 2 } = 1 / 6 := alpha_hopfParams
  refine ((hopf_oscillations _ hp).1.2.2.2.2.2.2.2.2.2 (by rw [hN]; norm_num)).1 ?_
  rw [hN, hα]
  norm_num [hopfParams]

/-- With `rc = 1/10 < α Kmin (1 - 1/N) = 2/15`, `E04` is linearly stable. -/
example : IsLinearlyStable { hopfParams with rc := 1 / 10 }
    (mosquitoEquilibrium { hopfParams with rc := 1 / 10 } 1 1) := by
  have hp : ({ hopfParams with rc := 1 / 10 } : Params).Admissible :=
    hopfParams_admissible.with_rc (by norm_num)
  have hN : offspringNumber { hopfParams with rc := 1 / 10 } = 5 := offspringNumber_hopfParams
  have hα : alpha { hopfParams with rc := 1 / 10 } = 1 / 6 := alpha_hopfParams
  refine ((hopf_oscillations _ hp).1.2.2.2.2.2.2.2.2.2 (by rw [hN]; norm_num)).2.2.1 ?_
  rw [hN, hα]
  norm_num [hopfParams]

/-- `E03 = (12/5, 6/5, 0)` and `E04 = (4/5, 2/5, 1)` for `hopfParams`. -/
example : mosquitoEquilibrium hopfParams 3 0 = ![12 / 5, 6 / 5, 0] ∧
    mosquitoEquilibrium hopfParams 1 1 = ![4 / 5, 2 / 5, 1] := by
  rw [mosquitoEquilibrium, mosquitoEquilibrium, offspringNumber_hopfParams]
  constructor <;> funext i <;> fin_cases i <;> norm_num [hopfParams]

/-- Every equilibrium of `hopfParams` with `0 < w < 1` is `(9/5, 9/10, 3/8)`. -/
example (y : Fin 3 → ℝ) (hy : vectorField hopfParams y = 0) (h0 : 0 < y 2) (h1 : y 2 < 1) :
    y = ![9 / 5, 9 / 10, 3 / 8] := by
  rw [← interiorEquilibrium_hopfParams]
  exact (hopf_oscillations hopfParams hopfParams_admissible).2.2.2.1 y hy h0 h1

/-! ### The hypothesis `N > 1` of the `E03` and Hopf clauses is needed -/

/-- With `b = 1`, `N = 1/2`: `α Kmax (1 - 1/N) = -1/2 < 3/10 = rc / rd`, but the state
`mosquitoEquilibrium p Kmax 0` is linearly unstable, so the `E03` clause needs `N > 1`. -/
example :
    alpha { hopfParams with b := 1 } * 3 * (1 - 1 / offspringNumber { hopfParams with b := 1 }) =
      -1 / 2 ∧ (-1 / 2 : ℝ) < (3 / 10 : ℝ) / 1 ∧
    IsLinearlyUnstable { hopfParams with b := 1 }
      (mosquitoEquilibrium { hopfParams with b := 1 } 3 0) := by
  have hp : ({ hopfParams with b := 1 } : Params).Admissible := by
    constructor <;> norm_num [hopfParams]
  have hN : offspringNumber { hopfParams with b := 1 } = 1 / 2 := by
    norm_num [offspringNumber, hopfParams]
  refine ⟨by rw [hN]; norm_num [alpha, hopfParams], by norm_num, ?_⟩
  have hK : carryingCapacity { hopfParams with b := 1 } 0 = 3 := by
    norm_num [carryingCapacity, hopfParams]
  obtain ⟨-, -, hγ⟩ := jacobian_mosquitoEquilibrium hp hK (by norm_num)
  refine isLinearlyUnstable_of_boundary_of_neg _
    (by change carryingCapacity _ 0 ≠ 0; rw [hK]; norm_num)
    (by change (0 : ℝ) * (1 - 0) = 0; ring) ?_
  rw [hγ, hN]
  norm_num [hopfParams]

/-- Parameters with `N = 1/2 < 1`, `B = -4`, `C = -5`, `B² - 4 C = 36 > 0` and `rc / rd = 1`, the
larger of `α (Kmax + Kmin)/2 (1 - 1/N) ± √(B² - 4 C)/2`. -/
noncomputable def lowParams : Params where
  r := 1 / 2
  b := 1
  νL := 1 / 4
  μL := 1 / 4
  μA := 1 / 2
  Kmax := 3
  Kmin := 1
  k := 3 / 16
  rc := 1
  rd := 1
  m := 2

lemma lowParams_admissible : lowParams.Admissible := by
  constructor <;> norm_num [lowParams]

lemma offspringNumber_lowParams : offspringNumber lowParams = 1 / 2 := by
  norm_num [offspringNumber, lowParams]

/-- The hypotheses of the Hopf clause other than `N > 1` hold for `lowParams`. -/
example : offspringNumber lowParams < 1 ∧ 4 * quadraticC lowParams < quadraticB lowParams ^ 2 ∧
    lowParams.rc / lowParams.rd = alpha lowParams * (lowParams.Kmax + lowParams.Kmin) / 2 *
        (1 - 1 / offspringNumber lowParams) +
      √(quadraticB lowParams ^ 2 - 4 * quadraticC lowParams) / 2 := by
  have hα : alpha lowParams = 1 := by norm_num [alpha, lowParams]
  have hB : quadraticB lowParams = -4 := by
    rw [quadraticB, hα, offspringNumber_lowParams]; norm_num [lowParams]
  have hC : quadraticC lowParams = -5 := by
    rw [quadraticC, hα, offspringNumber_lowParams]; norm_num [lowParams]
  have hsq : √(quadraticB lowParams ^ 2 - 4 * quadraticC lowParams) = 6 := by
    rw [hB, hC, show ((-4 : ℝ) ^ 2 - 4 * -5) = 6 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨by rw [offspringNumber_lowParams]; norm_num, by rw [hB, hC]; norm_num, ?_⟩
  rw [hsq, hα, offspringNumber_lowParams]
  norm_num [lowParams]

/-- **At `lowParams` (`N = 1/2`) no eigenvalue at `E05` is imaginary.** `E05 = (1, 1/2, 2)` lies
outside the state space, and no eigenvalue of the linearization at `E05` lies on the imaginary
axis, although the other hypotheses of the Hopf clause hold (the example above). -/
example : interiorEquilibrium lowParams = ![1, 1 / 2, 2] ∧ ∀ y : ℝ,
    ¬ (linCharpoly (vectorField lowParams) (interiorEquilibrium lowParams)).IsRoot
      ((y : ℂ) * Complex.I) := by
  have hE : interiorEquilibrium lowParams = ![1, 1 / 2, 2] := by
    rw [interiorEquilibrium, offspringNumber_lowParams]
    funext i
    fin_cases i <;> norm_num [lowParams]
  refine ⟨hE, fun y hy => ?_⟩
  rw [hE] at hy
  have hK : carryingCapacity lowParams ((![1, 1 / 2, 2] : Fin 3 → ℝ) 2) ≠ 0 := by
    norm_num [carryingCapacity, lowParams]
  rw [isRoot_linCharpoly_iff lowParams hK] at hy
  have hre := congrArg Complex.re hy
  norm_num [jacobian, carryingCapacity, lowParams] at hre
  nlinarith [sq_nonneg y]

end DomainsTest.Biology.Epidemiology.BreedingSiteControlGame
