/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ShiftVirtualObjective
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Tests for the shift step and the virtual objective (Lemma 8, Analysis II)

The tent curve `min (2q) (2 (1 - q))` is nondecreasing on `[0, 1/2]` and linear from `(1/2, 1)` to
`(1, 0)`. Cut at `z = 1/4`, where it is `1/2`:
* the objective inequality for this one buyer, through the public theorem;
* the source's form with a special buyer of scale `r₀ = 1/2`, so that `r₀ + r(1/4) = 1`:
  `r₀ + r(0) + ∫ (1 - (1 - Pr[Φ ≥ x])) ≤ 1 + ∫ (1 - (1 - Pr[Φ̃ ≥ x]))`, with `r(0) = 0`.
-/

open MeasureTheory Set Filter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExtTest.GameTheory.MechanismDesign.ShiftVirtualObjective

private lemma concave_affine (s t : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => s + t * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ a b _ _ hab => le_of_eq (by
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; ring)⟩

/-- The tent curve `min (2q) (2 (1 - q))`. -/
private noncomputable def tent (q : ℝ) : ℝ := min (2 * q) (2 * (1 - q))

private lemma tent_concave : ConcaveOn ℝ (Icc 0 1) tent := by
  refine ((concave_affine 0 2).inf (concave_affine 2 (-2))).congr fun q _ => ?_
  change min (0 + 2 * q) (2 + -2 * q) = min (2 * q) (2 * (1 - q))
  congr 1 <;> ring

private lemma tent_cont : ContinuousOn tent (Icc 0 1) := by unfold tent; fun_prop

private lemma tent_mono : MonotoneOn tent (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  simp only [tent]
  rw [min_eq_left (by linarith [hx.2]), min_eq_left (by linarith [hy.2])]
  linarith

private lemma tent_lin :
    ∀ q ∈ Icc (1 / 2 : ℝ) 1, tent q = tent (1 / 2) * (1 - q) / (1 - 1 / 2) := by
  intro q hq
  simp only [tent]
  rw [min_eq_right (by linarith [hq.1]), min_eq_right (by norm_num)]
  field_simp

private lemma tent_quarter : tent (1 / 4) = 1 / 2 := by norm_num [tent]
private lemma tent_zero : tent 0 = 0 := by norm_num [tent]

/-- The objective inequality for the tent buyer cut at `1/4`. -/
theorem tent_objective :
    ∑ _i : Fin 1, tent 0 + ∫ x in Ioi 0, (1 - ∏ _i : Fin 1, (1 - (virtualLaw tent).real (Ici x))) ≤
      ∑ _i : Fin 1, tent (1 / 4) +
        ∫ x in Ioi 0, (1 - ∏ _i : Fin 1, (1 - (virtualLaw (shift tent (1 / 2) (1 / 4))).real
          (Ici x))) :=
  sum_add_integral_virtualLaw_le_shift (r := fun _ => tent) (a := fun _ => 1 / 2)
    (z := fun _ => 1 / 4) (fun _ => tent_concave) (fun _ => tent_cont)
    (fun _ => by norm_num [tent]) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => tent_mono) (fun _ => tent_lin) (fun _ => by norm_num) (fun _ => by norm_num)

/-- The source's form with a special buyer of scale `1/2`: `1/2 + r(1/4) = 1`. -/
example : (1 / 2 : ℝ) + tent 0 + ∫ x in Ioi 0, (1 - (1 - (virtualLaw tent).real (Ici x))) ≤
    1 + ∫ x in Ioi 0, (1 - (1 - (virtualLaw (shift tent (1 / 2) (1 / 4))).real (Ici x))) := by
  have h := tent_objective
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton] at h
  rw [tent_quarter] at h
  linarith

#print axioms sum_add_integral_virtualLaw_le_shift

end MathlibExtTest.GameTheory.MechanismDesign.ShiftVirtualObjective
