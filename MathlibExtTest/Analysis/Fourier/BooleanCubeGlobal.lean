/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.BooleanCubeGlobal
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Regression tests for global functions on the p-biased cube -/

namespace BooleanCube

open scoped BigOperators

private noncomputable def quarter : Set.Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩
private noncomputable def half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

private def bit (x : BoolCube 1) : Bool := x 0
private def notBit (x : BoolCube 1) : Bool := !x 0
private def score (b : Bool) : ℝ := if b then 1 else 0

-- Compute the one-bit law by enumerating both assignments, independently of globalness.
private theorem biasedExpect_one (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube 1 → ℝ) :
    biasedExpect p f = p * f (fun _ => true) + (1 - p) * f (fun _ => false) := by
  rw [biasedExpect_eq_sum]
  let e : BoolCube 1 ≃ Bool := Equiv.funUnique _ _
  calc
    _ = ∑ b : Bool, (if b then (p : ℝ) else 1 - p) * f (fun _ => b) := by
      refine Fintype.sum_equiv e _ _ fun y => ?_
      have hy : (fun _ : Fin 1 => y 0) = y := by
        funext j
        rw [Subsingleton.elim j (0 : Fin 1)]
      change _ = (if y 0 then (p : ℝ) else 1 - p) * f (fun _ => y 0)
      rw [hy]
      simp
    _ = _ := by simp [Fintype.univ_bool]

private theorem one_finset_cases (S : Finset (Fin 1)) : S = ∅ ∨ S = {0} := by
  by_cases h : (0 : Fin 1) ∈ S
  · right
    ext j
    simpa [Subsingleton.elim j (0 : Fin 1)]
  · left
    apply Finset.eq_empty_iff_forall_notMem.2
    intro j
    simpa [Subsingleton.elim j (0 : Fin 1)] using h

private theorem singleton_assignment (a : (↑({0} : Finset (Fin 1)) : Set (Fin 1)) → Bool) :
    a = fun _ => a ⟨0, by simp⟩ := by
  funext j
  congr 1
  exact Subsingleton.elim _ _

-- Fixing `true` decreases the negated bit's measure from 3/4 to zero.
example : IsMeasureGlobal quarter 1 0 notBit := by
  constructor
  intro S _
  rcases one_finset_cases S with rfl | rfl
  · simp
  · simp [biasedExpect_one, notBit, quarter, Function.update_self]
    exact inv_le_one_of_one_le₀ (by norm_num)

-- For the bit itself the exact additive threshold is 3/4, not zero.
example : IsMeasureGlobal quarter 1 (3 / 4) bit := by
  constructor
  intro S _
  rcases one_finset_cases S with rfl | rfl
  · simp [bit, biasedExpect_one, quarter]
    norm_num
  · have hr (y : BoolCube 1) :
        restrict (fun z => if bit z then (1 : ℝ) else 0) {0} (fun _ => true) y = 1 := by
      rw [restrict_singleton]
      simp [bit]
    have hb : biasedExpect quarter (fun y => if bit y then (1 : ℝ) else 0) = 1 / 4 := by
      rw [biasedExpect_one]
      norm_num [quarter, bit]
    rw [funext hr, biasedExpect_const, hb]
    norm_num

example : ¬ IsMeasureGlobal quarter 1 0 bit := by
  intro h
  have H := h.le_of_card_le {0} (by simp)
  norm_num [bit, biasedExpect_one, quarter, Function.update_self] at H

-- Even when r = 0 the empty restriction is checked.
example : ¬ IsMeasureGlobal quarter 0 (-1) (fun _ : BoolCube 0 => false) := by
  intro h
  have H := h.le_of_card_le ∅ (by simp)
  norm_num at H

-- With no fixed coordinates the bit has norm exactly 1/2.
example : IsRestrictionNormGlobal quarter 0 (1 / 2) (score ∘ bit) := by
  constructor
  intro S hS a
  obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
  simp only [restrict_empty, biasedExpect_one, Function.comp_apply, bit, score, quarter]
  norm_num

-- Fixing `false` makes the negated bit the constant 1, which fails the norm bound.
example : ¬ IsRestrictionNormGlobal quarter 1 (9 / 10) (score ∘ notBit) := by
  intro h
  have H := h.le_of_card_le {0} (by simp) (fun _ => false)
  norm_num [biasedExpect_one, notBit, score, Function.update_self, quarter] at H

-- At the boundary ε = 1 both singleton assignments satisfy the norm bound.
example : IsRestrictionNormGlobal quarter 1 1 (score ∘ notBit) := by
  constructor
  intro S _ a
  rcases one_finset_cases S with rfl | rfl
  · rw [Real.sqrt_le_iff]
    norm_num [biasedExpect_one, notBit, score, quarter]
  · let b := a ⟨0, by simp⟩
    have ha : a = fun _ => b := singleton_assignment a
    have hr : restrict (score ∘ notBit) ({0} : Finset (Fin 1)) a = fun _ => score (!b) := by
      rw [ha]
      funext y
      rw [restrict_singleton]
      simp [notBit]
    change Real.sqrt (biasedExpect quarter
      (fun y => restrict (score ∘ notBit) ({0} : Finset (Fin 1)) a y ^ 2)) ≤ 1
    rw [hr, biasedExpect_const]
    cases b <;> norm_num [score]

example : ¬ IsRestrictionNormGlobal quarter 0 (-1) (fun _ : BoolCube 0 => 0) := by
  intro h
  have H := h.le_of_card_le ∅ (by simp) (fun _ => false)
  norm_num at H

-- Compute the squared indicator moment from the two masses.
example : Real.sqrt (biasedExpect quarter (fun x => (score (bit x)) ^ 2)) ^ 2 = 1 / 4 := by
  rw [biasedExpect_one]
  norm_num [bit, score, quarter]

-- The empty influence is the original second moment, even on a zero-dimensional cube.
example : generalizedInfluence quarter (fun _ : BoolCube 0 => 2) ∅ = 4 := by
  norm_num

example : generalizedInfluence quarter (score ∘ bit) ∅ = 1 / 4 := by
  norm_num [biasedExpect_one, bit, score, quarter]

-- A coordinate has its own singleton influence 1 and a different singleton influence 0.
example : generalizedInfluence quarter (fun x : BoolCube 2 => score (x 0)) {0} = 1 := by
  simp [generalizedInfluence_singleton, score, Function.update_self]

example : generalizedInfluence quarter (fun x : BoolCube 2 => score (x 0)) {1} = 0 := by
  simp [generalizedInfluence_singleton]

-- Check the uniform normalization independently by computing both influences.
example : generalizedInfluence half (score ∘ bit) {0} = 1 := by
  simp [generalizedInfluence_singleton, score, bit, Function.update_self]

example : boolInfluence (score ∘ bit) 0 = 1 / 4 := by
  rw [boolInfluence_eq_sum_sq]
  have h : ∀ x : BoolCube 1, (score (bit x) - score (bit (flipCoord x 0))) / 2 ^ 1 =
      cubeVal (x 0) / 2 := by
    intro x
    cases hx : x 0 <;> norm_num [bit, score, flipCoord_apply_self, hx]
  rw [← show (𝔼 x : BoolCube 1,
      ((score (bit x) - score (bit (flipCoord x 0))) / 2) ^ 2) =
      ∑ S with (0 : Fin 1) ∈ S, boolFourierCoeff 1 (score ∘ bit) S ^ 2 by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq, Finset.sum_filter]
    simp only [← Function.comp_apply (f := score) (g := bit), boolFourierCoeff_derivative,
      ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]]
  have hsq (x : BoolCube 1) : ((score (bit x) - score (bit (flipCoord x 0))) / 2) ^ 2 =
      (1 : ℝ) / 4 := by
    rw [← pow_one (2 : ℝ), h]
    cases x 0 <;> norm_num
  simp only [hsq, Fintype.expect_const]

-- A two-coordinate XOR has signed alternating difference -2, so D_{\u007b0,1\u007d} is -1/2 at p = 1/2.
private def xorScore (x : BoolCube 2) : ℝ := score (xor (x 0) (x 1))

example (y : BoolCube 2) : biasedDerivative half xorScore {0, 1} y = -1 / 2 := by
  have h₀ : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h₁ : (1 : Fin 2) ∉ (∅ : Finset (Fin 2)) := Finset.notMem_empty _
  rw [biasedDerivative_insert _ _ h₀]
  simp only [← insert_empty_eq (1 : Fin 2), biasedDerivative_insert _ _ h₁,
    biasedDerivative_empty]
  norm_num [half, xorScore, score, Function.update_apply]

-- Clients can use both bridges without accessing any model internals.
example : generalizedInfluence half (score ∘ bit) {0} = 4 * boolInfluence (score ∘ bit) 0 :=
  generalizedInfluence_singleton_half half rfl _ _

example (h : IsRestrictionNormGlobal quarter 1 1 (score ∘ notBit)) :
    biasedExpect quarter (restrict (score ∘ notBit) {0} (fun _ => false)) ≤ 1 := by
  simpa [score, Function.comp_def] using
    (isRestrictionNormGlobal_indicator_iff quarter 1 (by norm_num : (0 : ℝ) ≤ 1) notBit).1
      h {0} (by simp) (fun _ => false)

end BooleanCube
