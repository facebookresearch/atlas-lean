/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.KilledLinearBirthDeath
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the linear birth–death process with killing:

* the Riccati field at `0`, at `1` and at `1 / 2`, and the right-hand side of the forward equations
  at the point mass at `1`, computed from the definitions;
* an explicit solution of the forward equations: with no births and no deaths (`b = d = 0`) the
  process stays at its initial number `n` of individuals until it is killed, at rate `κ n`, so
  `p t n = e^{-κ n t}` and `p t m = 0` for `m ≠ n`;
* the duality for it: `φ t = z e^{-κ t}` solves `φ' = -κ φ`, the Riccati equation with `b = d = 0`,
  and `∑ m, p t m z^m = (z e^{-κ t})^n`;
* existence and uniqueness: every solution with `b = d = 0` is this one, and solutions exist for
  any nonnegative rates.
-/

open Set Real

namespace MathlibExtTest.Probability.KilledLinearBirthDeath

open MathlibExt.Probability.KilledLinearBirthDeath

example : riccati 2 3 5 0 = 3 := by norm_num [riccati]

example : riccati 2 3 5 1 = -5 := by norm_num [riccati]

/-- At `z = 1 / 2` with `b = d = κ = 1`: `1 / 4 - 3 / 2 + 1 = -1 / 4`. -/
example : riccati 1 1 1 (1 / 2) = -1 / 4 := by norm_num [riccati]

/-- From the point mass at `1`: the state `0` gains at rate `d`, the state `1` loses at rate
`b + d + κ`, the state `2` gains at rate `b`. -/
example (b d κ : ℝ) :
    forwardRHS b d κ (fun m ↦ if m = 1 then 1 else 0) 0 = d ∧
      forwardRHS b d κ (fun m ↦ if m = 1 then 1 else 0) 1 = -(b + d + κ) ∧
      forwardRHS b d κ (fun m ↦ if m = 1 then 1 else 0) 2 = b := by
  refine ⟨by simp [forwardRHS], by simp [forwardRHS], by simp [forwardRHS]⟩

/-- The law of the process with killing rate `κ` and no births or deaths, from `n` individuals. -/
noncomputable def pureKilling (κ : ℝ) (n : ℕ) (t : ℝ) (m : ℕ) : ℝ :=
  if m = n then exp (-(κ * n * t)) else 0

/-- **An explicit solution of the forward equations** (non-vacuity of `IsForwardSolution`): with
no births and no deaths and a killing rate `κ ≥ 0`, `p t n = e^{-κ n t}` and `p t m = 0` for
`m ≠ n`. -/
theorem isForwardSolution_pureKilling {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    IsForwardSolution 0 0 κ n (pureKilling κ n) where
  initial m := by simp [pureKilling]
  nonneg t _ m := by
    unfold pureKilling
    split_ifs <;> positivity
  le_one t ht m := by
    unfold pureKilling
    split_ifs
    · exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    · exact zero_le_one
  continuousOn m := by
    unfold pureKilling
    split_ifs
    · exact (continuous_exp.comp (by fun_prop)).continuousOn
    · exact continuousOn_const
  hasDerivAt t _ m := by
    have hd : HasDerivAt (fun τ ↦ exp (-(κ * n * τ))) (exp (-(κ * n * t)) * -(κ * n)) t := by
      have := ((hasDerivAt_id t).const_mul (κ * n)).neg.exp
      simpa using this
    rcases m with _ | m
    · rcases n with _ | n
      · simpa [pureKilling, forwardRHS] using hasDerivAt_const t (1 : ℝ)
      · simpa [pureKilling, forwardRHS] using hasDerivAt_const t (0 : ℝ)
    · by_cases hm : m + 1 = n
      · subst hm
        simp only [pureKilling, forwardRHS, ite_true]
        convert hd using 1
        push_cast
        simp
        ring
      · simp only [pureKilling, forwardRHS, hm, ite_false]
        convert hasDerivAt_const t (0 : ℝ) using 1
        simp

/-- `φ t = z e^{-κ t}` solves `φ' = -κ φ`, the Riccati equation with no births and no deaths. -/
theorem isIntegralCurveOn_exp (κ z : ℝ) :
    IsIntegralCurveOn (fun t ↦ z * exp (-(κ * t))) (fun _ ↦ riccati 0 0 κ) (Ici 0) := by
  intro t _
  have h1 : HasDerivAt (fun t ↦ -(κ * t)) (-κ) t := by
    have := (hasDerivAt_id t).const_mul (-κ)
    convert this using 1
    · funext x
      simp
    · simp
  have := h1.exp.const_mul z
  refine HasDerivAt.hasDerivWithinAt ?_
  convert this using 1
  simp only [riccati]
  ring

/-- **The duality with no births and no deaths**: `∑ m, p t m z^m = (z e^{-κ t})^n`, that is
`e^{-κ n t} z^n`, for `z ∈ [0, 1]`. -/
example {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m ↦ pureKilling κ n t m * z ^ m) ((z * exp (-(κ * t))) ^ n) := by
  have := (isForwardSolution_pureKilling hκ n).hasSum_pow le_rfl le_rfl hκ
    (isIntegralCurveOn_exp κ z) (by simpa using hz) ht
  simpa using this

/-- **Uniqueness**: with no births and no deaths, every solution of the forward equations from `n`
individuals is `pureKilling κ n`. -/
example {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} {p : ℝ → ℕ → ℝ} (hp : IsForwardSolution 0 0 κ n p) {t : ℝ}
    (ht : 0 ≤ t) : p t = pureKilling κ n t :=
  hp.eq le_rfl le_rfl hκ (isForwardSolution_pureKilling hκ n) ht

/-- **Existence** for rates `b = 1`, `d = 2`, `κ = 3` from `4` individuals, and the mass outside
the cemetery is at most `1`. -/
example : ∃ p, IsForwardSolution 1 2 3 4 p ∧ ∃ σ : ℝ, σ ≤ 1 ∧ HasSum (p 1) σ := by
  obtain ⟨p, hp⟩ := exists_isForwardSolution (b := 1) (d := 2) (κ := 3) (by norm_num)
    (by norm_num) (by norm_num) 4
  exact ⟨p, hp, hp.exists_hasSum_le_one (by norm_num) (by norm_num) (by norm_num) zero_le_one⟩

end MathlibExtTest.Probability.KilledLinearBirthDeath
