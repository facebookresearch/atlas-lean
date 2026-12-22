/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.Solenoid
import MathlibExt.Topology.Covering.Lemmas
import Mathlib.Tactic

noncomputable section

open Solenoid Set Function Filter Topology
open scoped unitInterval

namespace SolenoidTest

-- The dyadic residue thread 1/3 is in the first zero fiber. At stage 4 it is 11/16,
-- not 1/3 in the real circle. Its class has order three modulo the winding line.
private lemma three_unit : IsUnit (3 : ℤ_[2]) := by
  have hn : ¬ IsUnit (-(2 : ℤ_[2])) := PadicInt.not_isUnit_iff.mpr (by
    rw [norm_neg]; change ‖((2 : ℕ) : ℤ_[2])‖ < 1; rw [PadicInt.norm_p]; norm_num)
  simpa only [sub_neg_eq_add, show (1 : ℤ_[2]) + 2 = 3 by norm_num] using
    (IsLocalRing.isUnit_or_isUnit_one_sub_self (-(2 : ℤ_[2]))).resolve_left hn
private def third : ℤ_[2] := ↑three_unit.unit⁻¹
private lemma triple : (3 : ℤ_[2]) * third = 1 := by
  change (3 : ℤ_[2]) * ↑three_unit.unit⁻¹ = 1
  exact (congrArg (· * (↑three_unit.unit⁻¹ : ℤ_[2])) three_unit.unit_spec.symm).trans
    (Units.mul_inv _)
private lemma third_not_integer : third ∉ integers 2 := by
  rintro ⟨m, h⟩; change (m : ℤ_[2]) = third at h
  have hh := triple; rw [← h] at hh
  have eq : (3 : ℤ) * m = 1 := by exact_mod_cast hh
  omega
example : (vertical 2 third).val 4 = (↑(11 / 16 : ℝ) : UnitAddCircle) := by
  have h := congrArg (PadicInt.toZModPow 4 (p := 2)) triple
  rw [map_mul, map_ofNat, map_one] at h
  have hh : third.toZModPow 4 = 11 := (by decide : ∀ z : ZMod 16, 3 * z = 1 → z = 11) _ h
  rw [vertical_coord, hh, show (11 : ZMod (2 ^ 4)) = (11 : ℕ) by rfl, ZMod.toAddCircle_natCast]
  norm_num
example : ¬ Joined (0 : Space 2) (vertical 2 third) ∧
    Joined (0 : Space 2) (3 • vertical 2 third) := by
  constructor
  · rw [← (vertical 2).map_zero, vertical_joined_iff, sub_zero]; exact third_not_integer
  · rw [← map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, triple, ← (Int.cast_one (R := ℤ_[2])),
      vertical_int]
    exact (joined_iff ..).mpr ⟨1, by simp⟩
example : ZerothHomotopy.mk (vertical 2 (third + 5)) = ZerothHomotopy.mk (vertical 2 third) := by
  rw [← components_mk, ← components_mk]; apply congrArg (components 2)
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨5, ?_⟩; change ((5 : ℤ) : ℤ_[2]) = third + 5 - third; push_cast; abel

-- The winding line has different subspace behavior from the usual real line: its dyadic
-- powers converge to zero as threads, although the real parameters go to infinity.
private lemma winding_limit : Tendsto (fun k : ℕ ↦ line 2 ((2 : ℝ) ^ k)) atTop (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr; intro n
  apply tendsto_const_nhds.congr' ; filter_upwards [eventually_ge_atTop n] with k hk
  change (0 : UnitAddCircle) = (line 2 ((2 : ℝ) ^ k)).val n
  rw [line_coord]; change (0 : UnitAddCircle) = ↑((2 : ℝ) ^ k / (2 : ℝ) ^ n)
  rw [show (2 : ℝ) ^ k = 2 ^ (k - n) * 2 ^ n by rw [← pow_add, Nat.sub_add_cancel hk],
    mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))]
  symm; apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr; exact ⟨(2 : ℤ) ^ (k - n), by simp⟩
example : ¬ IsEmbedding (line 2) := by
  intro h
  have hl : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop (𝓝 0) :=
    h.tendsto_nhds_iff.mpr (by simpa [comp_def] using winding_limit)
  exact (not_tendsto_atTop_of_tendsto_nhds hl) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

-- Path lifting along this winding line is not an ordinary covering-space projection.
example : ¬ IsCoveringMap (line 2) := by
  intro h
  exact not_pathConnected 2 (h.surjective.pathConnectedSpace (continuous_line 2))

-- An actual path starting off the winding line: its only possible real increment is +2t.
example (v : C(I, ℝ)) (hv : ∀ t : I, vertical 2 third + line 2 (2 * (t : ℝ)) =
    vertical 2 third + line 2 (v t)) : v 1 = 2 ∧
    Joined (vertical 2 third) (vertical 2 (third + 2)) := by
  constructor
  · have he := line_injective 2 (add_left_cancel (hv 1)); simpa using he.symm
  · apply (joined_iff ..).mpr; refine ⟨2, ?_⟩; rw [map_add]
    exact congrArg (vertical 2 third + ·) (vertical_int 2 2)

end SolenoidTest
