/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependenceConditional

/-! # Tests for the conditional laws of PCWT laws -/

namespace MathlibExtTest.Probability.RecursiveIndependenceConditional

open MeasureTheory ProbabilityTheory MathlibExt.Probability.RecursiveIndependence

-- Given coordinate `0` of `Fin 3`, coordinates `1` and `2` are independent under the conditional
-- law at every value of coordinate `0` exactly when they are independent given coordinate `0`
-- under the joint law.
example (μ : Measure (Fin 3 → Bool)) [IsProbabilityMeasure μ] (hpos : ∀ x, μ {x} ≠ 0) :
    (∀ t, BlockCI (condDistrib (({0} : Finset (Fin 3))ᶜ.restrict (π := fun _ => Bool))
      ({0} : Finset (Fin 3)).restrict μ t) {⟨1, by simp⟩} {⟨2, by simp⟩} ∅) ↔
      BlockCI μ {1} {2} {0} := by
  rw [forall_blockCI_condDistrib_iff (E := fun _ => Bool) μ hpos {0} (by simp) (by simp)
    (by simp)]
  simp

-- On a product of one-point coordinates every block statement holds, under any probability law.
private theorem unitCI {W : Type*} [Fintype W] [DecidableEq W] (ν : Measure (W → PUnit))
    [IsProbabilityMeasure ν] (A B S : Finset W) : BlockCI ν A B S := by
  have eq : A.restrict (π := fun _ : W => PUnit) = fun _ => fun _ => PUnit.unit :=
    Subsingleton.elim _ _
  unfold BlockCI
  split
  · rw [eq]; exact indepFun_const_left _ _
  · rw [eq]; exact condIndepFun_const_left (μ := ν) _ _

private noncomputable abbrev unitLaw := Measure.pi (fun _ : Fin 3 => Measure.dirac PUnit.unit)

private theorem unit_count : Measure.pi (fun _ : Fin 3 => (Measure.count : Measure PUnit)) =
    unitLaw :=
  Measure.ext_of_singleton fun x => by simp [unitLaw, Measure.pi_singleton]

-- So the hypotheses of `isPCWT_conditional_of_invariant` can be met, at every block `T`.
example (T : Finset (Fin 3)) (t : ∀ _ : T, PUnit) :
    IsPCWT (condDistrib (Tᶜ.restrict (π := fun _ => PUnit)) T.restrict unitLaw t)
      (fun _ => Measure.count) :=
  isPCWT_conditional_of_invariant unitLaw
    ⟨unit_count ▸ Measure.AbsolutelyContinuous.rfl, unit_count ▸ Measure.AbsolutelyContinuous.rfl,
      ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ => unitCI .., fun _ _ _ _ _ _ _ _ _ _ _ _ =>
        Or.inl (unitCI ..)⟩⟩ T
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ => unitCI .., fun _ => unitCI ..⟩) t

end MathlibExtTest.Probability.RecursiveIndependenceConditional
