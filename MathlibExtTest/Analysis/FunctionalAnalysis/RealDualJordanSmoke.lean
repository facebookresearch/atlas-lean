/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.FunctionalAnalysis.ContinuousMapRealDualJordan
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical Jordan parts of a signed two-point functional

On the ordinary discrete two-point space, `F(f) = 3 f(false) - 2 f(true)` has
dual norm five. Its Jordan parts give masses three and two, with no cancellation
on the two nonnegative indicators. These values use the public decomposition
and norm identities, without unfolding its positive-part construction.

The zero-functional case works on every compact space, including the empty space.
-/

noncomputable section

namespace MathlibExtTest.Analysis.FunctionalAnalysis.RealDualJordanSmoke

open MathlibExt.Analysis.FunctionalAnalysis

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

private def left : C(Bool, ℝ) :=
  ⟨fun b => if b then 0 else 1, continuous_of_discreteTopology⟩

private def right : C(Bool, ℝ) :=
  ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩

private def sign : C(Bool, ℝ) := left - right

private def signedFunctional : StrongDual ℝ C(Bool, ℝ) :=
  (3 : ℝ) • ContinuousMap.evalCLM ℝ false -
    (2 : ℝ) • ContinuousMap.evalCLM ℝ true

private theorem signedFunctional_apply (f : C(Bool, ℝ)) :
    signedFunctional f = 3 * f false - 2 * f true := rfl

private theorem left_nonneg : (0 : C(Bool, ℝ)) ≤ left := by
  rw [ContinuousMap.le_def]
  intro b
  cases b <;> norm_num [left]

private theorem right_nonneg : (0 : C(Bool, ℝ)) ≤ right := by
  rw [ContinuousMap.le_def]
  intro b
  cases b <;> norm_num [right]

private theorem left_add_right : left + right = (1 : C(Bool, ℝ)) := by
  ext b
  cases b <;> norm_num [left, right]

private theorem sign_norm : ‖sign‖ = 1 := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le sign (by norm_num)).mpr
    intro b
    cases b <;> norm_num [sign, left, right]
  · simpa [sign, left, right] using sign.norm_coe_le_norm false

private theorem signedFunctional_norm : ‖signedFunctional‖ = 5 := by
  apply le_antisymm
  · apply signedFunctional.opNorm_le_bound (by norm_num)
    intro f
    rw [signedFunctional_apply]
    calc
      ‖3 * f false - 2 * f true‖ ≤ ‖3 * f false‖ + ‖2 * f true‖ :=
        norm_sub_le _ _
      _ = 3 * ‖f false‖ + 2 * ‖f true‖ := by
        rw [norm_mul, norm_mul]
        norm_num
      _ ≤ 3 * ‖f‖ + 2 * ‖f‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm false) (by norm_num))
          (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm true) (by norm_num))
      _ = 5 * ‖f‖ := by ring
  · have hv : signedFunctional sign = 5 := by
      norm_num [signedFunctional_apply, sign, left, right]
    have h := signedFunctional.le_opNorm sign
    rw [hv, sign_norm] at h
    norm_num at h ⊢
    exact h

private theorem jordan_masses :
    (realDualJordan signedFunctional).pos 1 = 3 ∧
      (realDualJordan signedFunctional).neg 1 = 2 := by
  let j := realDualJordan signedFunctional
  have hd := congrArg (fun L : StrongDual ℝ C(Bool, ℝ) => L 1) j.sub_eq
  change j.pos 1 - j.neg 1 = signedFunctional 1 at hd
  have hv : signedFunctional 1 = 1 := by
    norm_num [signedFunctional_apply]
  rw [hv] at hd
  have hm := j.norm_eq
  rw [signedFunctional_norm] at hm
  change j.pos 1 = 3 ∧ j.neg 1 = 2
  constructor <;> linarith

example :
    signedFunctional left = 3 ∧ signedFunctional right = -2 ∧
      ‖signedFunctional‖ = 5 := by
  refine ⟨?_, ?_, signedFunctional_norm⟩
  · norm_num [signedFunctional_apply, left]
  · norm_num [signedFunctional_apply, right]

example :
    let j := realDualJordan signedFunctional
    j.pos left = 3 ∧ j.neg left = 0 ∧ j.pos right = 0 ∧ j.neg right = 2 ∧
      ‖j.pos.toContinuousLinearMap‖ = 3 ∧ ‖j.neg.toContinuousLinearMap‖ = 2 := by
  let j := realDualJordan signedFunctional
  have hp1 : j.pos 1 = 3 := jordan_masses.1
  have hn1 : j.neg 1 = 2 := jordan_masses.2
  have hpR := j.pos.map_nonneg right_nonneg
  have hnL := j.neg.map_nonneg left_nonneg
  have hpSum : j.pos left + j.pos right = 3 := by
    calc
      j.pos left + j.pos right = j.pos (left + right) := (map_add j.pos _ _).symm
      _ = j.pos 1 := congrArg j.pos left_add_right
      _ = 3 := hp1
  have hdL := congrArg (fun L : StrongDual ℝ C(Bool, ℝ) => L left) j.sub_eq
  have hdR := congrArg (fun L : StrongDual ℝ C(Bool, ℝ) => L right) j.sub_eq
  change j.pos left - j.neg left = signedFunctional left at hdL
  change j.pos right - j.neg right = signedFunctional right at hdR
  have hvL : signedFunctional left = 3 := by norm_num [signedFunctional_apply, left]
  have hvR : signedFunctional right = -2 := by norm_num [signedFunctional_apply, right]
  rw [hvL] at hdL
  rw [hvR] at hdR
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · exact j.norm_pos.trans hp1
  · exact j.norm_neg.trans hn1

example (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    let j := realDualJordan (0 : StrongDual ℝ C(X, ℝ))
    j.pos 1 = 0 ∧ j.neg 1 = 0 ∧
      ‖j.pos.toContinuousLinearMap‖ = 0 ∧ ‖j.neg.toContinuousLinearMap‖ = 0 := by
  let j := realDualJordan (0 : StrongDual ℝ C(X, ℝ))
  have h1 : (0 : C(X, ℝ)) ≤ 1 := by
    rw [ContinuousMap.le_def]
    intro x
    change (0 : ℝ) ≤ 1
    norm_num
  have hp := j.pos.map_nonneg h1
  have hn := j.neg.map_nonneg h1
  have hm := j.norm_eq
  change ‖(0 : StrongDual ℝ C(X, ℝ))‖ = j.pos 1 + j.neg 1 at hm
  replace hm : (0 : ℝ) = j.pos 1 + j.neg 1 :=
    (ContinuousLinearMap.opNorm_zero (E := C(X, ℝ)) (F := ℝ)
      (σ₁₂ := RingHom.id ℝ)).symm.trans hm
  have hp0 : j.pos 1 = 0 := by linarith
  have hn0 : j.neg 1 = 0 := by linarith
  exact ⟨hp0, hn0, j.norm_pos.trans hp0, j.norm_neg.trans hn0⟩

end MathlibExtTest.Analysis.FunctionalAnalysis.RealDualJordanSmoke
