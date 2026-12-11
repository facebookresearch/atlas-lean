/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import MathlibExt.Combinatorics.MultivariateLaurentDomain

open MultivariateLaurent

example (n : ℕ) : absoluteConvergenceDomain (n := n) (fun _ => 0) = Set.univ := by
  simp [absoluteConvergenceDomain]

open scoped Classical in
example (a : ℂ) :
    absoluteConvergenceDomain (n := 1) (fun k => if k = fun _ => -1 then a else 0) =
      Set.univ := by
  unfold absoluteConvergenceDomain
  have hs : {z : Fin 1 → {z : ℂ // z ≠ 0} | Summable fun k : Fin 1 → ℤ =>
      ‖(if k = (fun _ => -1) then a else 0) * ∏ i, (z i : ℂ) ^ k i‖} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    apply summable_of_ne_finset_zero (s := {fun _ : Fin 1 => (-1 : ℤ)})
    intro k hk
    simp only [Finset.mem_singleton] at hk
    rw [ite_eq_right hk, zero_mul, norm_zero]
  rw [hs, interior_univ]

example : (fun _ : Fin 1 => (⟨1, one_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∉
    absoluteConvergenceDomain (n := 1) (fun _ => 1) := by
  intro h
  have hs := interior_subset h
  have hn : Summable (fun _ : Fin 1 → ℤ => (1 : ℝ)) := by
    simpa using hs
  have : Finite (Fin 1 → ℤ) := Finite.of_summable_const zero_lt_one hn
  let : Infinite (Fin 1 → ℤ) := Infinite.of_injective
    (fun z : ℤ => fun _ : Fin 1 => z) (fun _ _ h => congrFun h 0)
  exact not_finite (Fin 1 → ℤ)

private def nonpositiveCoeffs (k : Fin 1 → ℤ) : ℂ := if k 0 ≤ 0 then 1 else 0

private lemma summable_nonpositiveCoeffs_iff (z : Fin 1 → {z : ℂ // z ≠ 0}) :
    (Summable fun k : Fin 1 → ℤ => ‖nonpositiveCoeffs k * ∏ i, (z i : ℂ) ^ k i‖) ↔
      1 < ‖(z 0 : ℂ)‖ := by
  let f : ℤ → ℝ := fun k => ‖(if k ≤ 0 then (1 : ℂ) else 0) * (z 0 : ℂ) ^ k‖
  let e : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun k _ => k
      invFun := fun k => k 0
      left_inv := fun _ => rfl
      right_inv := fun k => funext fun i => congrArg k (Subsingleton.elim 0 i) }
  have hf : (Summable fun k : Fin 1 → ℤ => ‖nonpositiveCoeffs k * ∏ i, (z i : ℂ) ^ k i‖) ↔
      Summable f := by
    rw [← e.summable_iff]
    simp only [Fin.prod_univ_one, nonpositiveCoeffs]
    rfl
  have hnat : Summable (fun n : ℕ => f n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hpos : 0 < n := Nat.pos_of_ne_zero (by simpa using hn)
    have hz : 0 < (n : ℤ) := by exact_mod_cast hpos
    change ‖(if (n : ℤ) ≤ 0 then (1 : ℂ) else 0) * (z 0 : ℂ) ^ (n : ℤ)‖ = 0
    rw [ite_eq_right (not_le_of_gt hz), zero_mul, norm_zero]
  have hnegative : (fun n : ℕ => f (-(n : ℤ))) = fun n => ‖(z 0 : ℂ)‖⁻¹ ^ n := by
    funext n
    simp [f, zpow_neg, zpow_natCast, norm_inv, norm_pow]
  rw [hf, summable_int_iff_summable_nat_and_neg, and_iff_right hnat, hnegative,
    summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_lt_one₀ (norm_pos_iff.mpr (z 0).property)

/-- The negative geometric series converges outside the closed unit disc in the punctured plane.
This checks that the defining summand uses both the evaluation point and the negative exponents. -/
private lemma nonpositiveCoeffs_domain :
    absoluteConvergenceDomain nonpositiveCoeffs = {z | 1 < ‖(z 0 : ℂ)‖} := by
  have hopen : IsOpen {z : Fin 1 → {z : ℂ // z ≠ 0} | 1 < ‖(z 0 : ℂ)‖} :=
    isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply 0)).norm
  unfold absoluteConvergenceDomain
  rw [show {z : Fin 1 → {z : ℂ // z ≠ 0} | Summable fun k : Fin 1 → ℤ =>
      ‖nonpositiveCoeffs k * ∏ i, (z i : ℂ) ^ k i‖} = {z | 1 < ‖(z 0 : ℂ)‖} from
    Set.ext summable_nonpositiveCoeffs_iff, hopen.interior_eq]
