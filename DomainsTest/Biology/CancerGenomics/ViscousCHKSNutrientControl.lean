/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for the viscous Cahn–Hilliard–Keller–Segel nutrient control model.

* The logarithmic potential vanishes at `0` and is even.
* `timeTrace` at time `0` is the initial value.
* Both bounds of a control box are admissible controls, and the cost is nonnegative under
  `CostData.Assumptions`.
* `fieldSub` subtracts every witness.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.ViscousCHKSNutrientControl

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.MultispeciesCHKS (CylField)
open Domains.Biology.CancerGenomics.ViscousCHKSNutrientControl

theorem logPotential_zero (c₀ : ℝ) : logPotential c₀ 0 = 0 := by
  simp [logPotential]

theorem logPotential_neg (c₀ r : ℝ) : logPotential c₀ (-r) = logPotential c₀ r := by
  simp only [logPotential, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem timeTrace_zero (w : CylField) (w₀ : E 2 → ℝ) (x : E 2) : timeTrace w w₀ 0 x = w₀ x := by
  simp [timeTrace]

theorem umin_mem_admissibleControls {M : Model} {B : ControlBox} (hB : B.Assumptions M) :
    B.umin ∈ M.admissibleControls B :=
  ⟨hB.umin_memLp, hB.le.mono fun _ hz => ⟨le_rfl, hz⟩⟩

theorem umax_mem_admissibleControls {M : Model} {B : ControlBox} (hB : B.Assumptions M) :
    B.umax ∈ M.admissibleControls B :=
  ⟨hB.umax_memLp, hB.le.mono fun _ hz => ⟨hz, le_rfl⟩⟩

theorem cost_nonneg {M : Model} {c : CostData} (hc : c.Assumptions M) (u : ℝ × E 2 → ℝ)
    (S : State) : 0 ≤ M.cost c u S := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  unfold Model.cost
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_ <;>
    refine mul_nonneg (div_nonneg ?_ h2) (integral_nonneg fun _ => sq_nonneg _)
  exacts [hc.α₁_nonneg, hc.α₂_nonneg, hc.α₃_nonneg, hc.α₄_nonneg, hc.α₅_nonneg]

theorem fieldSub_witnesses (w w' : CylField) :
    (fieldSub w w').val = w.val - w'.val ∧ (fieldSub w w').dx = w.dx - w'.dx ∧
      (fieldSub w w').dt = w.dt - w'.dt ∧ (fieldSub w w').dtdx = w.dtdx - w'.dtdx :=
  ⟨rfl, rfl, rfl, rfl⟩

end DomainsTest.Biology.CancerGenomics.ViscousCHKSNutrientControl
