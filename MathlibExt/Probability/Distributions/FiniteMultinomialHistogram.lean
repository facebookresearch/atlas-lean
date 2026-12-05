/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Multinomial

import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Statistics.ExactTests.MultinomialTotals

/-!
# Multinomial histograms of a finite independent sample

For `n` mutually independent draws from a finite set of measurable cells, all with the same
probability law, the cell counts have a multinomial law. The draws need not extend to an
infinite i.i.d. sequence on the original space: their joint law agrees with that of the first
`n` coordinates of the canonical product measure.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Finset

/-- Let `n` mutually independent draws from a finite set of measurable cells have common
probability law `ν`. Their histogram has the multinomial law with size `n` and cell weights
`ν.real {c}`: the count for `c` is the number of draws equal to `c`. This includes `n = 0`
and cells of probability zero. -/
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
