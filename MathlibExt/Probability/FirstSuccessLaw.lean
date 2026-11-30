/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import MathlibExt.Probability.TotalVariationDistance

import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Ring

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
of getting a success in `s` on the first draw, plus the probability weight of failure times the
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

namespace MathlibExt.Probability.TotalVariationDistance

open scoped unitInterval

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Total variation from a mixture to its first component.** For probability measures `μ` and
`ν` and a weight `r ∈ [0,1]`, the distance from $(1-r)\mu + r\nu$ to $\mu$ is $r$ times the
distance from $\nu$ to $\mu$. -/
theorem totalVariationDist_mixture_left (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (r : I) :
    totalVariationDist (unitInterval.toNNReal (σ r) • μ + unitInterval.toNNReal r • ν) μ =
      (r : ℝ) * totalVariationDist ν μ := by
  let f := fun s : {s : Set Ω // MeasurableSet s} => |ν.real s.1 - μ.real s.1|
  have hterm (s : Set Ω) :
      |(unitInterval.toNNReal (σ r) • μ + unitInterval.toNNReal r • ν).real s - μ.real s| =
        (r : ℝ) * |ν.real s - μ.real s| := by
    rw [measureReal_add_apply]
    simp only [measureReal_nnreal_smul_apply, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
    conv_rhs => rw [← abs_of_nonneg r.2.1, ← abs_mul]
    congr 1
    ring
  change (⨆ s : {s : Set Ω // MeasurableSet s},
    |(unitInterval.toNNReal (σ r) • μ + unitInterval.toNNReal r • ν).real s.1 - μ.real s.1|) =
      (r : ℝ) * ⨆ s, f s
  simp only [hterm]
  change (⨆ s, (r : ℝ) * f s) = (r : ℝ) * ⨆ s, f s
  rcases r.2.1.eq_or_lt with hr | hr
  · simp [← hr]
  have hbounded : BddAbove (range f) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
       (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  exact ((OrderIso.mulLeft₀ (r : ℝ) hr).map_ciSup hbounded).symm

end MathlibExt.Probability.TotalVariationDistance
