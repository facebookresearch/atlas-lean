/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TraceReconstruction

open scoped ENNReal NNReal

namespace MathlibExtTest.InformationTheory.TraceReconstruction

open MathlibExt.InformationTheory.TraceReconstruction

-- Keep nonadjacent positions. The order of their symbols is preserved.
example : traceOfMask (fun i : Fin 4 => i == 3) (fun i => i == 0 || i == 3) = [false, true] := by
  decide

-- Keeping two different positions of a constant input leaves the same observable trace.
example :
    traceOfMask (fun _ : Fin 2 => true) (fun i => i == 0) =
      traceOfMask (fun _ : Fin 2 => true) (fun i => i == 1) := by
  decide

example : traceLaw 0 (by simp) (fun i : Fin 2 => i == 1) = PMF.pure [false, true] := by
  rw [traceLaw_zero]
  rfl

example : traceLaw 1 le_rfl (fun i : Fin 2 => i == 1) = PMF.pure [] := by
  exact traceLaw_one _

private def oneBitMasks : (Fin 1 → Bool) ≃ Bool where
  toFun keep := keep 0
  invFun b := fun _ => b
  left_inv keep := funext fun i => congrArg keep (Subsingleton.elim 0 i)
  right_inv _ := rfl

private theorem oneBitTraceMass (q : ℝ≥0) (hq : q ≤ 1) (w : List Bool) :
    traceLaw q hq (fun _ : Fin 1 => true) w =
      (if w = [] then (q : ℝ≥0∞) else 0) +
        (if w = [true] then ((1 - q : ℝ≥0) : ℝ≥0∞) else 0) := by
  rw [traceLaw_apply, ← oneBitMasks.symm.sum_comp, Fintype.sum_bool]
  have hTrue : traceOfMask (fun _ : Fin 1 => true) (oneBitMasks.symm true) = [true] := by decide
  have hFalse : traceOfMask (fun _ : Fin 1 => true) (oneBitMasks.symm false) = [] := by decide
  rw [hTrue, hFalse]
  simp [maskLaw_apply, oneBitMasks, add_comm]

-- This mixed tuple can occur with independent masks but not if the two draws share one mask.
example (q : ℝ≥0) (hq : q ≤ 1) :
    traceExperiment 2 q hq (fun _ : Fin 1 => true) (fun j => if j = 0 then [] else [true]) =
      (q : ℝ≥0∞) * ((1 - q : ℝ≥0) : ℝ≥0∞) := by
  rw [traceExperiment_apply_eq_prod, Fin.prod_univ_two]
  simp [oneBitTraceMass]

-- A two-position all-retained mask has the product of the two retention probabilities.
example (q : ℝ≥0) (hq : q ≤ 1) :
    maskLaw 2 q hq (fun _ => true) = ((1 - q : ℝ≥0) : ℝ≥0∞) ^ 2 := by
  rw [maskLaw_apply, Finset.prod_const]
  simp

-- Two observations on the certain-deletion channel give only two empty traces. The estimator
-- reports the wrong word on that sample; its values on other samples are not constrained.
example :
    reconstructionSuccess (n := 1) (m := 2) 1 le_rfl
      (fun z => PMF.pure (fun _ => z 0 != [] || z 1 != [])) (fun _ => true) = 0 := by
  rw [reconstructionSuccess, traceExperiment_one, PMF.pure_bind]
  apply PMF.pure_apply_of_ne
  intro h
  have h0 := congrFun h (0 : Fin 1)
  simp at h0

-- The very same estimator returns the other possible length-one word with certainty.
example :
    reconstructionSuccess (n := 1) (m := 2) 1 le_rfl
      (fun z => PMF.pure (fun _ => z 0 != [] || z 1 != [])) (fun _ => false) = 1 := by
  rw [reconstructionSuccess, traceExperiment_one, PMF.pure_bind]
  change PMF.pure (fun _ : Fin 1 => false) (fun _ => false) = 1
  exact PMF.pure_apply_self _

private theorem complexity_eq_top_of_no_budget (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) (s : ℝ≥0∞)
    (h : ∀ m, ¬ SufficientBudget n q hq s m) : sampleComplexity n q hq s = ⊤ := by
  have hEmpty : {k : ℝ≥0∞ | ∃ m : ℕ, SufficientBudget n q hq s m ∧ k = (m : ℝ≥0∞)} = ∅ := by
    ext k
    constructor
    · rintro ⟨m, hm, _⟩
      exact (h m hm).elim
    · simp
  rw [sampleComplexity, hEmpty, sInf_empty]

-- No probability law can achieve a success threshold greater than one.
example (q : ℝ≥0) (hq : q ≤ 1) : sampleComplexity 1 q hq 2 = ⊤ := by
  apply complexity_eq_top_of_no_budget
  intro m
  rintro ⟨estimate, hs⟩
  have h : (2 : ℝ≥0∞) ≤ 1 := (hs (fun _ => false)).trans (PMF.coe_le_one _ _)
  norm_num at h

-- The empty word is always recovered by the constant estimator, without any observations.
example (q : ℝ≥0) (hq : q ≤ 1) : sampleComplexity 0 q hq 1 = 0 := by
  unfold sampleComplexity
  refine le_antisymm (sInf_le ?_) bot_le
  refine ⟨0, ?_, by simp⟩
  let emptyWord : Fin 0 → Bool := fun i => Fin.elim0 i
  refine ⟨fun _ => PMF.pure emptyWord, fun word => ?_⟩
  have h : word = emptyWord := funext fun i => Fin.elim0 i
  simp only [reconstructionSuccess, PMF.bind_const, h, PMF.pure_apply_self, le_refl]

-- Certain deletion makes both one-bit words indistinguishable, regardless of sample count.
-- A single estimator cannot place mass one on each of the two words on that common sample.
example : sampleComplexity 1 1 le_rfl 1 = ⊤ := by
  apply complexity_eq_top_of_no_budget
  intro m
  rintro ⟨estimate, hs⟩
  let no : Fin 1 → Bool := fun _ => false
  let yes : Fin 1 → Bool := fun _ => true
  let p := estimate (fun _ => [])
  have hp (word : Fin 1 → Bool) : p word = 1 := by
    refine le_antisymm (PMF.coe_le_one _ _) ?_
    simpa only [reconstructionSuccess, traceExperiment_one, PMF.pure_bind, p] using hs word
  have hNo := (PMF.apply_eq_one_iff p no).mp (hp no)
  have hYes := (PMF.apply_eq_one_iff p yes).mp (hp yes)
  have h : no = yes := Set.singleton_injective (hNo.symm.trans hYes)
  have h0 := congrFun h (0 : Fin 1)
  simp [no, yes] at h0

#print axioms MathlibExt.InformationTheory.TraceReconstruction.maskLaw_apply
#print axioms MathlibExt.InformationTheory.TraceReconstruction.traceExperiment_apply
#print axioms MathlibExt.InformationTheory.TraceReconstruction.sampleComplexity_mono

end MathlibExtTest.InformationTheory.TraceReconstruction
