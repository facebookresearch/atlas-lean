/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.YuleObservationSets
import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import Domains.Biology.PopulationGenetics.YuleFamilySize

/-! # Independent family-size counts in the Yule immigration model -/

open MeasureTheory ProbabilityTheory PoissonProcess Real Set
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

/-- The mark set of families of size `i` at `t`: exactly `i` of their birth times, including
founding, are no later than `t`. As in `familySize`, an infinite set has cardinality zero.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §2, equations (1)–(2). -/
private def sizeClass (t : ℝ) (i : ℕ) : Set (ℝ × (ℕ → ℝ)) :=
  {p | {j : ℕ | p.1 + ∑ l ∈ Finset.range j, p.2 l ≤ t}.ncard = i}

private lemma measurableSet_sizeClass (t : ℝ) (i : ℕ) : MeasurableSet (sizeClass t i) := by
  apply MeasurableSet.preimage (measurableSet_singleton i)
  apply measurable_ncard.comp
  refine measurable_set_iff.mpr fun j ↦ measurableSet_setOfPred.mp ?_
  exact measurableSet_le (measurable_fst.add (Finset.measurable_sum (Finset.range j) fun l _ ↦
    (measurable_pi_apply l).comp measurable_snd)) measurable_const

private lemma sizeClass_supported (t : ℝ≥0) (i : ℕ) (x : ℝ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hh : (x, w) ∈ sizeClass t (i + 1)) : x ≤ t := by
  have hp : 0 < {j : ℕ | x + ∑ l ∈ Finset.range j, w l ≤ t}.ncard :=
    (show 0 < i+1 by omega).trans_eq hh.symm
  obtain ⟨j,hj⟩ := (ncard_pos (finite_of_ncard_pos hp)).mp hp
  exact (le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.range j) (fun l _ ↦ hw l))).trans hj

private lemma sizeClass_intensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} (h : IsYuleImmigration θ T E P)
    (hθ : 0 < θ) (t : ℝ≥0) (n : ℕ) :
    (∫ x in (0:ℝ)..t, familyHoldingLaw.real (Prod.mk x ⁻¹' sizeClass t (n+1))) =
      (1-exp (-(t:ℝ)))^(n+1) / ((n:ℝ)+1) := by
  have hr : HasLaw (fun ω j ↦ E 0 j ω) familyHoldingLaw P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ familyHoldingLaw) 0).hasLaw.comp
      h.hasLaw_familyRows
  have hsec (x : ℝ) (hx : x ≤ t) : familyHoldingLaw.real (Prod.mk x ⁻¹' sizeClass t (n+1)) =
      exp (x-t) * (1-exp (x-t))^n := by
    have hmeas : MeasurableSet (Prod.mk x ⁻¹' sizeClass t (n+1)) :=
      (measurableSet_sizeClass t (n+1)).preimage (measurable_const.prodMk measurable_id)
    change familyHoldingLaw.real {w | (x,w) ∈ sizeClass t (n+1)} = _
    rw [← hr.measureReal_eq (p := fun w ↦ (x, w) ∈ sizeClass t (n+1)) hmeas]
    convert h.prob_familySize_succ hθ 0 n (sub_nonneg.mpr hx) using 1
    · congr 1
      ext ω
      simp only [sizeClass, mem_ofPred_eq, familySize, birthTime, Finset.range_zero,
        Finset.sum_empty, add_zero, add_le_add_iff_left]
      have hset : {j : ℕ | x + ∑ l ∈ Finset.range j, E 0 l ω ≤ t} =
          {j : ℕ | (∑ l ∈ Finset.range j, E 0 l ω) ≤ t-x} := by
        ext j
        simp only [mem_ofPred_eq]; constructor <;> intro h' <;> linarith
      rw [hset]
    · rw [neg_sub]
  rw [intervalIntegral.integral_congr (g := fun x ↦ exp (x-t)*(1-exp (x-t))^n)
    (fun x hx ↦ hsec x ((uIcc_of_le t.coe_nonneg ▸ hx).2))]
  let F (x : ℝ) := -(1-exp (x-t))^(n+1) / ((n:ℝ)+1)
  have hd (x : ℝ) : HasDerivAt F (exp (x-t)*(1-exp (x-t))^n) x := by
    have he : HasDerivAt (fun x : ℝ ↦ exp (x-t)) (exp (x-t)) x := by
      simpa using ((hasDerivAt_id x).sub_const (t:ℝ)).exp
    convert (((he.const_sub 1).fun_pow (n+1)).neg.div_const ((n:ℝ)+1)) using 1
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (by exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp [F, neg_div]

/-- At `t ≥ 0` the positive size-class counts of immigrant families are jointly independent,
with the number in class `i ≥ 1` Poisson of parameter `θ (1 - exp (-t))^i / i`.

Sources: da Silva, Jamshidpey and Tavaré, arXiv:2210.07307v2, §2, equation (2). -/
public theorem IsYuleImmigration.sizeCount_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} (h : IsYuleImmigration θ T E P)
    (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t) :
    iIndepFun (fun i : ℕ ↦ sizeCount T E (i+1) t) P ∧
      ∀ i : ℕ, 1 ≤ i → HasLaw (sizeCount T E i t)
        (poissonMeasure (Real.toNNReal (θ * (1-exp (-t))^i / i))) P := by
  have := h.isProbabilityMeasure hθ
  let τ : ℝ≥0 := ⟨t, ht⟩
  let r (i : ℕ) := ((θ:ℝ) * (1-exp (-t))^(i+1) / ((i:ℝ)+1)).toNNReal
  have hfinite {ι : Type} [Fintype ι] (idx : ι → ℕ) (hinj : Function.Injective idx) :
      HasLaw (fun ω i ↦ sizeCount T E (idx i + 1) t ω)
        (Measure.pi fun i ↦ poissonMeasure (r (idx i))) P := by
    let A (i : ι) := sizeClass t (idx i+1)
    have hd : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (hinj (Nat.add_right_cancel (hi.symm.trans hj)))
    have hl := h.hasLaw_familyMarkCount hθ τ A (fun i ↦ measurableSet_sizeClass t _) hd
    have hRate (i : ι) :
        ((θ:ℝ) * ∫ x in (0:ℝ)..τ, familyHoldingLaw.real (Prod.mk x ⁻¹' A i)).toNNReal =
          r (idx i) := by
      rw [show (∫ x in (0:ℝ)..τ, familyHoldingLaw.real (Prod.mk x ⁻¹' A i)) = _ from
        sizeClass_intensity h hθ τ (idx i)]
      change ((θ:ℝ) * (_ / _)).toNNReal = ((θ:ℝ) * _ / _).toNNReal
      rw [show (τ : ℝ) = t from rfl, mul_div_assoc]
    simp_rw [hRate] at hl
    apply hl.congr
    have hh (i : ι) := h.ae_familyMarkCount_eq_ncard hθ τ (A i) (sizeClass_supported τ (idx i))
    filter_upwards [ae_all_iff.mpr hh] with ω hω
    funext i
    exact (hω i).symm
  have hm (i : ℕ) : HasLaw (sizeCount T E (i+1) t) (poissonMeasure (r i)) P :=
    (measurePreserving_eval (fun _ : Unit ↦ poissonMeasure (r i)) ()).hasLaw.comp
      (hfinite (fun _ : Unit ↦ i) (fun _ _ _ ↦ Subsingleton.elim _ _))
  refine ⟨iIndepFun_iff_finset.mpr (fun s ↦ ?_), ?_⟩
  · exact (iIndepFun_iff_hasLaw_pi_pi (fun i : s ↦ hm i.val)).mpr
      (hfinite (fun i : s ↦ i.val) Subtype.val_injective)
  · rintro (_ | i) hi
    · omega
    · simpa [r] using hm i

end Domains.Biology.PopulationGenetics.YuleImmigration
