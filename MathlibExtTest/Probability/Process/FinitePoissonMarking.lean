/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic
import MathlibExt.Probability.Process.FinitePoissonMarking

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FinitePoissonMarkingTest

local instance : MeasurableSpace (Option Bool) := ⊤

private abbrev Sample := (ℕ → ℝ) × (ℕ → Option Bool)

private noncomputable def bias : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩

private noncomputable def marks : Measure (Option Bool) :=
  bernoulliMeasure (some true) (some false) bias

private noncomputable def arrivals : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ expMeasure 3

private noncomputable def labels : Measure (ℕ → Option Bool) :=
  Measure.infinitePi fun _ ↦ marks

private noncomputable def law : Measure Sample := arrivals.prod labels

private noncomputable def marked (c : Option Bool) (t : ℝ≥0) (ω : Sample) : ℕ :=
  PoissonProcess.markedCount (fun s (w : Sample) ↦ PoissonProcess.count Function.eval s w.1)
    (fun j w ↦ w.2 j) c t ω

example : (IsPoissonProcess (marked (some true)) 1 law) ∧
    (IsPoissonProcess (marked (some false)) 2 law) ∧
    (IsPoissonProcess (marked none) 0 law) ∧
    iIndepFun (fun c ω t ↦ marked c t ω) law := by
  have hexp : IsProbabilityMeasure (expMeasure 3) := isProbabilityMeasure_expMeasure (by norm_num)
  have hmarks : IsProbabilityMeasure marks := by
    unfold marks
    infer_instance
  have hArrivals : IsProbabilityMeasure arrivals := by
    unfold arrivals
    infer_instance
  have hLabels : IsProbabilityMeasure labels := by
    unfold labels
    infer_instance
  have hLaw : IsProbabilityMeasure law := by
    unfold law
    infer_instance
  have hfst : MeasurePreserving (Prod.fst : Sample → ℕ → ℝ) law arrivals :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Sample → ℕ → Option Bool) law labels :=
    measurePreserving_snd
  let T (j : ℕ) (w : Sample) := w.1 j
  let Z (j : ℕ) (w : Sample) := w.2 j
  have hT₀ (j : ℕ) : HasLaw (fun ω : ℕ → ℝ ↦ ω j) (expMeasure 3) arrivals :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure 3) j).hasLaw
  have hT (j : ℕ) : HasLaw (T j) (expMeasure 3) law := hfst.hasLaw |> (hT₀ j).comp
  have hZ (j : ℕ) : HasLaw (Z j) marks law :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ marks) j).comp_hasLaw hsnd.hasLaw
  have hiT : iIndepFun T law :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hT hfst.measurable.aemeasurable).2 hfst.hasLaw
  have hiZ : iIndepFun Z law :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hZ hsnd.measurable.aemeasurable).2 hsnd.hasLaw
  let N (t : ℝ≥0) (w : Sample) := PoissonProcess.count Function.eval t w.1
  have hN : IsPoissonProcess N 3 law := by
    have h := PoissonProcess.isPoissonProcess_count (r := (3 : ℝ≥0)) (by norm_num)
      (fun j ↦ by simpa only [NNReal.coe_ofNat] using hT j) hiT
    exact h
  have hNZ : IndepFun (fun w t ↦ N t w) (fun w j ↦ Z j w) law := by
    have hiT₀ : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) arrivals :=
      iIndepFun_infinitePi (P := fun _ ↦ expMeasure 3) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
    have hp (t : ℝ≥0) : AEMeasurable (PoissonProcess.count Function.eval t) arrivals :=
      (PoissonProcess.hasLaw_count (r := (3 : ℝ≥0)) (by norm_num)
        (fun j ↦ by simpa only [NNReal.coe_ofNat] using hT₀ j) hiT₀ t).aemeasurable
    refine IndepFun.process_indepFun₀ (X := N) (Y := Prod.snd)
      (fun t ↦ (hp t).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving)
      hsnd.measurable.aemeasurable ?_
    intro I
    exact indepFun_prod₀ (μ := arrivals) (ν := labels)
      (.of_eval fun (t : I) ↦ hp t) aemeasurable_id
  obtain ⟨h, hind⟩ := hN.markedCount hZ hiZ hNZ
  have htrue : (3 : ℝ≥0) * (marks.real {some true}).toNNReal = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ measureReal_nonneg]
    norm_num [marks, bias, bernoulliMeasure_real_apply_of_mem_of_notMem]
  have hfalse : (3 : ℝ≥0) * (marks.real {some false}).toNNReal = 2 := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ measureReal_nonneg]
    norm_num [marks, bias, bernoulliMeasure_real_apply_of_notMem_of_mem]
  have hnone : (3 : ℝ≥0) * (marks.real {none}).toNNReal = 0 := by
    rw [marks, bernoulliMeasure_real_apply_of_notMem_of_notMem _ (measurableSet_singleton _)
      (by simp) (by simp), Real.toNNReal_zero, mul_zero]
  exact ⟨htrue ▸ h (some true), hfalse ▸ h (some false), hnone ▸ h none, hind⟩

end FinitePoissonMarkingTest
