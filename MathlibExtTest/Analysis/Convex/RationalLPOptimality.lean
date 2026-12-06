/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.RationalLPOptimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Concrete clients and sharp hypotheses for rational LP certificate existence. -/

@[expose] public section

namespace MathlibExtTest.Analysis.Convex.RationalLPOptimality

open MathlibExt.Analysis.Convex.RationalLPCertificate
open scoped Matrix

private def two : Matrix (Fin 1) (Fin 1) ℚ := fun _ _ => 2
private def unit : Fin 1 → ℚ := fun _ => 1

-- Maximize x subject to 2x ≤ 1, x ≥ 0. Supply only real feasibility and an upper bound;
-- in particular we do not supply an optimum or dual prices to the existence theorem.
example : ∃ x y, checksLPGap 1 1 two unit unit x y 0 = true := by
  apply exists_checksLPGap_zero
  · refine ⟨0, le_rfl, fun i => ?_⟩
    norm_num [unit]
  · refine ⟨1 / 2, fun z _ hz => ?_⟩
    have h := hz 0
    simp [two, unit, Matrix.mulVec, dotProduct, Matrix.map_apply] at h ⊢
    linarith

-- The certificate cannot be replaced by an integer optimum or integer price.
example (x y : Fin 1 → ℚ) (h : checksLPGap 1 1 two unit unit x y 0 = true) :
    x 0 = 1/2 ∧ y 0 = 1/2 := by
  obtain ⟨_, hp, _, hd, _, hg⟩ := (checksLPGap_eq_true_iff ..).mp h
  have hp' := hp 0
  have hd' := hd 0
  simp [two, unit, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hp' hd' hg
  constructor <;> linarith

example : checksLPGap 1 1 two unit unit (fun _ => 1/2) (fun _ => 1/2) 0 = true := by
  rw [checksLPGap_eq_true_iff]
  norm_num [two, unit, Matrix.mulVec, dotProduct, Matrix.transpose_apply]

example : checksLPGap 1 1 two unit unit (fun _ => 0) (fun _ => 1/2) 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hg := ((checksLPGap_eq_true_iff ..).mp h).2.2.2.2.2
  norm_num [unit, dotProduct] at hg

-- An infeasible row 0 ≤ -1 rules out every certificate, not just one attempted witness.
example (x y : Fin 1 → ℚ) : checksLPGap 1 1 0 (-unit) unit x y 0 ≠ true := by
  intro h
  have hp := ((checksLPGap_eq_true_iff ..).mp h).2.1 0
  norm_num [unit] at hp

-- Without an objective bound: maximize x ≥ 0, with the redundant row 0 ≤ 1.
example (x y : Fin 1 → ℚ) : checksLPGap 1 1 0 unit unit x y 0 ≠ true := by
  intro h
  have hd := ((checksLPGap_eq_true_iff ..).mp h).2.2.2.1 0
  norm_num [unit] at hd

-- An unbounded feasible region is permitted when the objective is bounded; here there are
-- no rows and the objective is identically zero on the whole nonnegative ray.
theorem certificate_exists_on_zero_cost_ray : ∃ x y, checksLPGap 0 1 0 0 0 x y 0 = true := by
  apply exists_checksLPGap_zero
  · exact ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  · exact ⟨0, fun _ _ _ => by simp [dotProduct]⟩

end MathlibExtTest.Analysis.Convex.RationalLPOptimality
