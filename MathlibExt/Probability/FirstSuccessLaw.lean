/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# First-success output laws

One attempt is a probability law on `Unit ⊕ Ω`: `Sum.inl ()` is failure and `Sum.inr x` is
success with output `x`. A retry uses a fresh draw from the same law. The output is the first
successful value or a fixed fallback if the budget is exhausted.
-/

@[expose] public section

open MeasureTheory Set

namespace MathlibExt.Probability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **First-success output law.** With budget zero the output is the fallback `d`. With budget
`k + 1`, the output measure is the mass of successful outputs of one draw from `a` (the comap
along `Sum.inr`), plus the remaining `k`-attempt law weighted by the mass at `Sum.inl ()`.
For probability `a` this describes fresh independent draws up to the first success or exhaustion. -/
noncomputable def firstSuccessLaw (a : Measure (Unit ⊕ Ω)) (d : Ω) : ℕ → Measure Ω
  | 0 => Measure.dirac d
  | k + 1 => a.comap Sum.inr + a {Sum.inl ()} • firstSuccessLaw a d k

/-- **Zero attempts.** The output law with no draws is the Dirac measure at the fallback `d`. -/
@[simp] theorem firstSuccessLaw_zero (a : Measure (Unit ⊕ Ω)) (d : Ω) :
    firstSuccessLaw a d 0 = Measure.dirac d := rfl

/-- **Event mass after one more attempt.** The mass of a measurable output event `s` is the mass
of getting a success in `s` on the first draw, plus the failure mass `a {Sum.inl ()}` times the
mass of `s` for the remaining `k` attempts. This identity holds for any measure `a`. -/
theorem firstSuccessLaw_succ_apply (a : Measure (Unit ⊕ Ω)) (d : Ω) (k : ℕ)
    {s : Set Ω} (hs : MeasurableSet s) :
    firstSuccessLaw a d (k + 1) s =
      a (Sum.inr '' s) + a {Sum.inl ()} * firstSuccessLaw a d k s := by
  rw [firstSuccessLaw, add_apply, smul_apply,
    Measure.comap_apply _ Sum.inr_injective (fun _ ht => ht.inr_image) _ hs, smul_eq_mul]

/-- **Normalization of the first-success law.** If `a` is a probability measure, the first-success
law with any finite attempt budget and fixed fallback is a probability measure. -/
instance (a : Measure (Unit ⊕ Ω)) [IsProbabilityMeasure a] (d : Ω) (k : ℕ) :
    IsProbabilityMeasure (firstSuccessLaw a d k) := by
  induction k with
  | zero => rw [firstSuccessLaw_zero]; infer_instance
  | succ k ih =>
    refine ⟨?_⟩
    have hfail : (range (Sum.inr : Ω → Unit ⊕ Ω))ᶜ = {Sum.inl ()} := by
      ext x
      cases x <;> simp
    simpa [firstSuccessLaw_succ_apply a d k MeasurableSet.univ, ih.measure_univ, hfail] using
      (prob_add_prob_compl (μ := a) measurableSet_range_inr)

end MathlibExt.Probability
