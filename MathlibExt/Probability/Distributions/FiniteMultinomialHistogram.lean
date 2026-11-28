/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ExactTests.MultinomialTotals
import Mathlib.Probability.Independence.InfinitePi

/-!
# Multinomial histograms of a finite independent sample

For a family indexed by `Fin n` it is not necessary to assume that the observations extend
to an infinite i.i.d. sequence on the original probability space. Compare the law of the
finite tuple with that of the first `n` coordinates of the canonical product measure, then
apply the sequence histogram theorem there.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Finset

/-- The histogram of a finite family of independent draws with common law `ν` is multinomial,
with the actual singleton probabilities of `ν` as its parameters. This includes the empty
family and cells of mass zero. -/
theorem iIndepFun.hasLaw_fin_histogram {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {ν : Measure ι} [IsProbabilityMeasure ν] {n : ℕ} {X : Fin n → Ω → ι}
    (hX : ∀ i, HasLaw (X i) ν μ) (hind : iIndepFun X μ) :
    HasLaw (fun ω c => #{i | X i ω = c})
      (multinomial n (fun c => ν.real {c}) (fun _ => measureReal_nonneg)
        (by simp)).toMeasure μ := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let C : ℕ → (ℕ → ι) → ι := Function.eval
  have hC (i : ℕ) : HasLaw (C i) ν P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).hasLaw
  have hi : iIndepFun C P := iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have h := MathlibExt.Probability.Statistics.ExactTests.hasLaw_counts_multinomial
    (μ := P) (X := C) (fun i => measurable_pi_apply i) hi
    (fun i c => (hC i).measureReal_eq (p := (· = c)) (measurableSet_singleton c))
    (fun _ => measureReal_nonneg) (by simp) n
  let H (x : Fin n → ι) (c : ι) := #{i | x i = c}
  apply HasLaw.comp_of_hasLaw_comp (f := H) (measurable_of_countable H).aemeasurable
    ((hi.precomp Fin.val_injective).hasLaw_pi (fun i => hC i.val)) (hind.hasLaw_pi hX)
  convert h using 1
  · funext ω c
    simp only [H, card_filter, C, Function.eval]
    exact Fin.sum_univ_eq_sum_range (fun i => if ω i = c then 1 else 0) n
  · simp only [Set.ofPred_eq_eq_singleton]

end ProbabilityTheory
