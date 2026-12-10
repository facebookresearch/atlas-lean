/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.NestedSubclassAccuracy
import Mathlib.Tactic.NormNum

/-!
# Nested-subclass accuracy examples

`DomainsTest.Biology.Neuroscience.NestedSubclassAccuracy` tests two subclasses per class on
Gaussian product measures, with zero subclass variance or equal positive within-
and between-subclass variances. The positive model also exercises strict ICC
monotonicity, the half-accuracy characterization, decrease in subclass count,
and convergence to one half.

Source: H. Jamalabadi, S. Alizadeh, M. Schönauer, C. Leibold and S. Gais,
"Multivariate classification of neuroimaging data with nested subclasses: Biased
accuracy and implications for hypothesis testing", PLoS Computational Biology (2018),
https://doi.org/10.1371/journal.pcbi.1006486.
-/

namespace DomainsTest.Biology.Neuroscience.NestedSubclassAccuracy

open MeasureTheory ProbabilityTheory Real Filter Topology
open WantedExt.Biology.NestedSubclassAccuracyWanted

private abbrev Index := Fin 2 ⊕ (Fin 2 ⊕ (Fin 1 ⊕ Fin 1))

private noncomputable def laws (s : NNReal) : Index → Measure ℝ :=
  Sum.elim (fun _ => gaussianReal 0 s)
    (Sum.elim (fun _ => gaussianReal 0 s)
      (Sum.elim (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)))

private noncomputable def model (s : NNReal) : Measure (Index → ℝ) := Measure.pi (laws s)

private instance laws_probability (s : NNReal) (i : Index) : IsProbabilityMeasure (laws s i) := by
  rcases i with i | i
  · dsimp [laws]; infer_instance
  · rcases i with i | i
    · dsimp [laws]; infer_instance
    · rcases i with i | i <;> dsimp [laws] <;> infer_instance

private instance model_probability (s : NNReal) : IsProbabilityMeasure (model s) := by
  dsimp [model]
  infer_instance

private def X (i : Fin 2) (ω : Index → ℝ) : ℝ := ω (Sum.inl i)

private def Y (i : Fin 2) (ω : Index → ℝ) : ℝ := ω (Sum.inr (Sum.inl i))

private def Wx (ω : Index → ℝ) : ℝ := ω (Sum.inr (Sum.inr (Sum.inl 0)))

private def Wy (ω : Index → ℝ) : ℝ := ω (Sum.inr (Sum.inr (Sum.inr 0)))

private lemma model_laws (σS : ℝ) :
    (∀ i, HasLaw (X i) (gaussianReal 0 (subclassVar σS)) (model (subclassVar σS))) ∧
    (∀ i, HasLaw (Y i) (gaussianReal 0 (subclassVar σS)) (model (subclassVar σS))) ∧
    HasLaw Wx (gaussianReal 0 (withinVar 1)) (model (subclassVar σS)) ∧
    HasLaw Wy (gaussianReal 0 (withinVar 1)) (model (subclassVar σS)) := by
  have h1 : withinVar 1 = 1 := by
    apply NNReal.eq
    change (1 : ℝ) ^ 2 = 1
    norm_num
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact (measurePreserving_eval (laws (subclassVar σS)) (Sum.inl i)).hasLaw
  · exact (measurePreserving_eval (laws (subclassVar σS)) (Sum.inr (Sum.inl i))).hasLaw
  · rw [h1]
    exact (measurePreserving_eval (laws (subclassVar σS))
      (Sum.inr (Sum.inr (Sum.inl 0)))).hasLaw
  · rw [h1]
    exact (measurePreserving_eval (laws (subclassVar σS))
      (Sum.inr (Sum.inr (Sum.inr 0)))).hasLaw

private lemma model_indep (s : NNReal) : iIndepFun (noiseFamily X Y Wx Wy) (model s) := by
  have he : noiseFamily X Y Wx Wy = (fun (i : Index) (ω : Index → ℝ) => ω i) := by
    funext i ω
    rcases i with i | i
    · rfl
    · rcases i with i | i
      · rfl
      · rcases i with i | i
        · have hi : i = 0 := Subsingleton.elim _ _
          subst i
          rfl
        · have hi : i = 0 := Subsingleton.elim _ _
          subst i
          rfl
  rw [he]
  exact iIndepFun_pi (X := fun _ x => x) (fun _ => measurable_id.aemeasurable)

example : chanceAccuracy (model (subclassVar 0)) X Y Wx Wy 0 1 = 1 / 2 := by
  obtain ⟨hx, hy, hwx, hwy⟩ := model_laws 0
  have h := chanceAccuracy_nestedSubclasses 2 (by norm_num) 0 1 0 (by norm_num)
    (by norm_num [totalVar]) (model (subclassVar 0)) X Y Wx Wy 0 1
    (fun i => measurable_pi_apply _) (fun i => measurable_pi_apply _)
    (measurable_pi_apply _) (measurable_pi_apply _) hx hy hwx hwy
    (model_indep (subclassVar 0))
  simpa [icc, closedForm] using h.1

example :
    chanceAccuracy (model (subclassVar 1)) X Y Wx Wy 0 1 =
      1 - (1 / π) * arctan √6 ∧
    closedForm 2 (1 / 4) < closedForm 2 (3 / 4) ∧
    closedForm 2 (1 / 2) ≠ 1 / 2 ∧
    closedForm 4 (1 / 2) < closedForm 2 (1 / 2) ∧
    Tendsto (fun K : ℕ => closedForm K (1 / 2)) atTop (𝓝 (1 / 2 : ℝ)) := by
  obtain ⟨hx, hy, hwx, hwy⟩ := model_laws 1
  have h := chanceAccuracy_nestedSubclasses 2 (by norm_num) 0 1 1 (by norm_num)
    (by norm_num [totalVar]) (model (subclassVar 1)) X Y Wx Wy 0 1
    (fun i => measurable_pi_apply _) (fun i => measurable_pi_apply _)
    (measurable_pi_apply _) (measurable_pi_apply _) hx hy hwx hwy
    (model_indep (subclassVar 1))
  refine ⟨?_, h.2.1 (by norm_num) (by norm_num) (by norm_num), ?_,
    h.2.2.2.1 _ (by norm_num) 2 4 (by norm_num) (by norm_num),
    h.2.2.2.2 _ (by norm_num)⟩
  · convert h.1 using 1; norm_num [icc, totalVar, closedForm]
  · intro he
    have hz := (h.2.2.1 (1 / 2) (by norm_num)).1 he
    norm_num at hz

end DomainsTest.Biology.Neuroscience.NestedSubclassAccuracy
