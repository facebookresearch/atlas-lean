/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.CompositeMotifSig
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Finset Domains.Biology.Omics.CompositeMotifSig
open scoped NNReal

noncomputable section

namespace DomainsTest.Biology.Omics.CompositeMotifSig

/-! ### Edge cases of the definition -/

-- The empty motif, and a word observed `0` times, have Sig score `0` under a probability
-- measure.
example {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℕ) (k : ι → ℕ) : sigScore P X k ∅ = 0 := by
  simp [sigScore]

example {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℕ) (k : ι → ℕ) (m : ι) (hm : k m = 0) : sigScore P X k {m} = 0 := by
  simp [sigScore, hm]

/-! ### Two words with independent Poisson counts of means `1` and `2`

The counts are the coordinates of the product of the two Poisson laws, so the hypotheses of the
main results hold. -/

private def rate : Fin 2 → ℝ≥0 := ![1, 2]

private abbrev P₂ : Measure (Fin 2 → ℕ) := Measure.pi fun i ↦ poissonMeasure (rate i)

private def X₂ (i : Fin 2) (ω : Fin 2 → ℕ) : ℕ := ω i

private lemma indep₂ : iIndepFun (fun i : (univ : Finset (Fin 2)) ↦ X₂ i) P₂ :=
  (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp Subtype.val_injective

private lemma law₂ (i : Fin 2) : HasLaw (X₂ i) (poissonMeasure (rate i)) P₂ :=
  (measurePreserving_eval (fun i ↦ poissonMeasure (rate i)) i).hasLaw

private lemma rate_pos (i : Fin 2) : 0 < rate i := by
  fin_cases i <;> simp [rate]

-- With observed counts `k = (1, 0)`, the composite count `X_0 + X_1` is Poisson with mean `3`,
-- so `Sig({0, 1}) = -log (1 - e^{-3})`.
example : sigScore P₂ X₂ ![1, 0] univ = -Real.log (1 - Real.exp (-3)) := by
  rw [sigScore_eq_neg_log_one_sub_poissonCDF indep₂ (fun i _ ↦ law₂ i) (by decide)]
  norm_num [Fin.sum_univ_two, rate, poissonCDF_zero_right]

-- The bound and the averaging step apply to every choice of observed counts.
example (k : Fin 2 → ℕ) :
    sigScore P₂ X₂ k univ ≤ ∑ i, sigScore P₂ X₂ k {i} ∧
      ∃ i ∈ (univ : Finset (Fin 2)), sigScore P₂ X₂ k univ / 2 ≤ sigScore P₂ X₂ k {i} := by
  obtain ⟨hle, hex⟩ := sigScore_le_sum_sigScore_and_exists_ge (k := k) indep₂
    (fun i _ ↦ law₂ i) fun i _ ↦ rate_pos i
  simpa using And.intro hle (hex univ_nonempty)

-- A single word with mean `1` observed once has Sig score `-log (1 - e^{-1})`.
example : sigScore P₂ X₂ ![1, 0] {0} = -Real.log (1 - Real.exp (-1)) := by
  have hind : iIndepFun (fun i : ({0} : Finset (Fin 2)) ↦ X₂ i) P₂ :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).precomp Subtype.val_injective
  rw [sigScore_eq_neg_log_one_sub_poissonCDF hind (fun i _ ↦ law₂ i) (by decide)]
  norm_num [rate, poissonCDF_zero_right]

end DomainsTest.Biology.Omics.CompositeMotifSig
