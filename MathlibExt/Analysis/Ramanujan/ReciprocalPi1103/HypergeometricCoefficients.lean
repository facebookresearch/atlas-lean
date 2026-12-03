/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The coefficients of `₃F₂(1/2, 1/4, 3/4; 1, 1; z)`

Ramanujan's series (44) and Clausen's relation for `₂F₁(1/4, 3/4; 1; ·)` both use the
coefficient `(1/2)ₙ (1/4)ₙ (3/4)ₙ / (n!)³`. It is the generalized hypergeometric coefficient
`generalizedHypergeometricCoefficient {1/2, 1/4, 3/4} {1, 1}`, since `(1)ₙ = n!`, and the
matching real function is the sum of `generalizedHypergeometricSeries {1/2, 1/4, 3/4} {1, 1}`.
This file fixes notation for both and records the closed form, the bounds `0 ≤ cₙ ≤ 1` and the
expansion of the sum as a `tsum`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103

open MetaMathlibExt.GeneralizedHypergeometric

-- `ramanujanCoeff n = (1/2)ₙ (1/4)ₙ (3/4)ₙ / (n!)³`.
scoped notation "ramanujanCoeff" =>
  generalizedHypergeometricCoefficient ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ) ({1, 1} : Multiset ℝ)

-- `ramanujanSeries z = ₃F₂(1/2, 1/4, 3/4; 1, 1; z)` for real `z`.
scoped notation "ramanujanSeries" =>
  FormalMultilinearSeries.sum (generalizedHypergeometricSeries (A := ℝ)
    ({1 / 2, 1 / 4, 3 / 4} : Multiset ℝ) ({1, 1} : Multiset ℝ))

-- The closed form, in the order of `ramanujan1103Term_eq_pochhammer`.
theorem ramanujanCoeff_eq (n : ℕ) :
    ramanujanCoeff n = (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (3 / 4) / (n.factorial : ℝ) ^ 3 := by
  have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) = n.factorial := ascPochhammer_eval_one ℝ n
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [generalizedHypergeometricCoefficient, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, h1]
  field_simp

private lemma ascPochhammer_eval_pos_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval a ∧ (ascPochhammer ℝ n).eval a ≤ n.factorial := by
  refine ⟨ascPochhammer_pos n a ha0, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm ((n : ℝ) + 1)]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

theorem ramanujanCoeff_nonneg (n : ℕ) : 0 ≤ ramanujanCoeff n := by
  rw [ramanujanCoeff_eq]
  have h1 := (ascPochhammer_eval_pos_le (a := 1 / 4) (by norm_num) (by norm_num) n).1
  have h2 := (ascPochhammer_eval_pos_le (a := 1 / 2) (by norm_num) (by norm_num) n).1
  have h3 := (ascPochhammer_eval_pos_le (a := 3 / 4) (by norm_num) (by norm_num) n).1
  positivity

theorem ramanujanCoeff_le_one (n : ℕ) : ramanujanCoeff n ≤ 1 := by
  rw [ramanujanCoeff_eq]
  obtain ⟨h1, h1'⟩ := ascPochhammer_eval_pos_le (a := 1 / 4) (by norm_num) (by norm_num) n
  obtain ⟨h2, h2'⟩ := ascPochhammer_eval_pos_le (a := 1 / 2) (by norm_num) (by norm_num) n
  obtain ⟨h3, h3'⟩ := ascPochhammer_eval_pos_le (a := 3 / 4) (by norm_num) (by norm_num) n
  rw [div_le_one (by positivity)]
  calc _ ≤ (n.factorial : ℝ) * n.factorial * n.factorial := by gcongr
    _ = (n.factorial : ℝ) ^ 3 := by ring

theorem ramanujanSeries_eq_tsum (z : ℝ) :
    ramanujanSeries z = ∑' n : ℕ, ramanujanCoeff n * z ^ n := by
  refine tsum_congr fun n => ?_
  rw [generalizedHypergeometricSeries_apply_eq, smul_eq_mul]

end Ramanujan1103

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
