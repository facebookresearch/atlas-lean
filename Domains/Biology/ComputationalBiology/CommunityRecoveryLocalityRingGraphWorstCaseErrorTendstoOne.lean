/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Converse of the information limit on rings

The theorem `ringGraph_worstCaseError_tendsto_one` proves the converse in Theorem 1 of
Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016.

On a spaced set of ring vertices, the likelihood evidence from edges leaving the set is
independent across vertices. Exponential tilting bounds the mean contribution from one vertex.
The posterior bound uses single-vertex flips at vertices with no sampled edge inside the set.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

open Filter Topology
open Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal


private instance : Countable (SampleList Bool) :=
  (show Function.Injective (SampleList.toList (α := Bool)) from
    by rintro ⟨a⟩ ⟨b⟩ rfl; rfl).countable

/-- The excess of corrupted over correct samples relative to a proposed parity. -/
private def score (p : Bool) (l : List Bool) : ℝ :=
  (l.map fun b => if xor b p then (1 : ℝ) else -1).sum

private noncomputable def edgeLaw (lam : ℝ≥0) (q : unitInterval) (p : Bool) :
    Measure (SampleList Bool) :=
  ((poissonSamples lam (noisyBit q p)).map SampleList.mk).toMeasure

private instance (lam : ℝ≥0) (q : unitInterval) (p : Bool) :
    IsProbabilityMeasure (edgeLaw lam q p) := by
  unfold edgeLaw
  infer_instance

private theorem edgeLaw_singleton (lam : ℝ≥0) (q : unitInterval) (p : Bool)
    (l : List Bool) :
    edgeLaw lam q p {SampleList.mk l} = poissonSamples lam (noisyBit q p) l := by
  rw [edgeLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
  rw [tsum_eq_single l]
  · simp
  · intro a ha
    simp [Ne.symm ha]

private noncomputable def bitMoment (q : ℝ) (t : ℝ) : ℝ :=
  q * Real.exp t + (1 - q) * Real.exp (-t)

private theorem bitMoment_pos (q : unitInterval) (t : ℝ) : 0 < bitMoment q t := by
  have hq := unitInterval.nonneg q
  have hq' := sub_nonneg.mpr (unitInterval.le_one q)
  have hp := Real.exp_pos t
  have hp' := Real.exp_pos (-t)
  unfold bitMoment
  by_cases h : (q : ℝ) = 0
  · simp [h, hp']
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hq (Ne.symm h)) hp)
      (mul_nonneg hq' hp'.le)

private theorem poisson_reweight (lam : ℝ≥0) (q q' : unitInterval) (p : Bool)
    (t C : ℝ) (hC : 0 ≤ C)
    (hbit : ∀ b : Bool, flipMass q b * ENNReal.ofReal (Real.exp (if b then t else -t)) =
      ENNReal.ofReal C * flipMass q' b) (l : List Bool) :
    poissonSamples lam (noisyBit q p) l * ENNReal.ofReal (Real.exp (t * score p l)) =
      ENNReal.ofReal (Real.exp ((lam : ℝ) * (C - 1))) *
        poissonSamples (lam * C.toNNReal) (noisyBit q' p) l := by
  have hlist : ∀ a : List Bool,
      (a.map (noisyBit q p)).prod * ENNReal.ofReal (Real.exp (t * score p a)) =
        ENNReal.ofReal C ^ a.length * (a.map (noisyBit q' p)).prod := by
    intro a
    induction a with
    | nil => simp [score]
    | cons b a ih =>
      have hsign : t * (if xor b p then (1 : ℝ) else -1) =
          if xor b p then t else -t := by split <;> simp
      simp only [score, List.map_cons, List.sum_cons, mul_add, hsign, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _), List.prod_cons, List.length_cons, pow_succ,
        noisyBit, PMF.ofFintype_apply] at ih ⊢
      rw [mul_mul_mul_comm, hbit, ih]
      ac_rfl
  rw [poissonSamples_apply, poissonSamples_apply, mul_assoc, hlist, ← mul_assoc,
    ← ENNReal.ofReal_pow hC, ← ENNReal.ofReal_mul (by positivity : 0 ≤
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ l.length / l.length.factorial)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 2
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hC, mul_pow]
  have he : (lam : ℝ) * (C - 1) + -((lam : ℝ) * C) = -(lam : ℝ) := by ring
  rw [show Real.exp ((lam : ℝ) * (C - 1)) *
    (Real.exp (-((lam : ℝ) * C)) * ((lam : ℝ) ^ l.length * C ^ l.length) /
      (l.length.factorial : ℝ)) =
    Real.exp ((lam : ℝ) * (C - 1) + -((lam : ℝ) * C)) *
      ((lam : ℝ) ^ l.length * C ^ l.length) / (l.length.factorial : ℝ) by
        rw [Real.exp_add]; ring, he]
  ring

private theorem edge_moment (lam : ℝ≥0) (q : unitInterval) (p : Bool) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (t * score p y.toList)) ∂edgeLaw lam q p =
      ENNReal.ofReal (Real.exp ((lam : ℝ) * (bitMoment q t - 1))) := by
  let C := bitMoment q t
  have hC : 0 < C := bitMoment_pos q t
  let q' : unitInterval := ⟨(q : ℝ) * Real.exp t / C,
    div_nonneg (mul_nonneg (unitInterval.nonneg q) (Real.exp_nonneg _)) hC.le,
    (div_le_one hC).mpr (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (unitInterval.le_one q)) (Real.exp_nonneg _)))⟩
  have htrue : C * (q' : ℝ) = (q : ℝ) * Real.exp t := by
    dsimp [q']
    field_simp
  have hfalse : C * (1 - (q' : ℝ)) = (1 - (q : ℝ)) * Real.exp (-t) := by
    rw [mul_sub, mul_one, htrue]
    dsimp [C, bitMoment]
    ring
  have hb (b : Bool) : flipMass q b * ENNReal.ofReal (Real.exp (if b then t else -t)) =
      ENNReal.ofReal C * flipMass q' b := by
    cases b <;> simp only [flipMass, Bool.false_eq_true, ↓reduceIte] <;>
      rw [← ENNReal.ofReal_mul hC.le] <;>
      first
      | rw [← ENNReal.ofReal_mul (unitInterval.nonneg q), htrue]
      | rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (unitInterval.le_one q)), hfalse]
  rw [lintegral_countable']
  have hsum : (∑' y : SampleList Bool, edgeLaw (lam * C.toNNReal) q' p {y}) = 1 := by
    calc
      _ = ∫⁻ _y, (1 : ℝ≥0∞) ∂edgeLaw (lam * C.toNNReal) q' p := by
        rw [lintegral_countable']
        simp
      _ = 1 := by simp
  calc
    _ = ∑' y : SampleList Bool, ENNReal.ofReal (Real.exp ((lam : ℝ) * (C - 1))) *
        edgeLaw (lam * C.toNNReal) q' p {y} := by
      congr 1 with y
      cases y with
      | mk l =>
        rw [edgeLaw_singleton, edgeLaw_singleton, mul_comm,
          poisson_reweight lam q q' p t C hC.le hb]
    _ = _ := by rw [ENNReal.tsum_mul_left, hsum, mul_one]

set_option maxHeartbeats 600000 in
-- The finite product of coordinate integrals takes extra elaboration at the dependent types.
private theorem lintegral_score_sum {ι : Type*} [Fintype ι] (p : ι → Bool) (s : Finset ι)
    (lam : ℝ≥0) (q : unitInterval) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (t * ∑ e ∈ s, score (p e) (y e).toList))
      ∂Measure.pi (fun e => edgeLaw lam q (p e)) =
      ENNReal.ofReal (Real.exp ((lam : ℝ) * s.card * (bitMoment q t - 1))) := by
  let f (e : ι) (a : SampleList Bool) := ENNReal.ofReal (Real.exp (t * score (p e) a.toList))
  let μ (e : ι) := edgeLaw lam q (p e)
  let M := ENNReal.ofReal (Real.exp ((lam : ℝ) * (bitMoment q t - 1)))
  have hf (e : ι) : Measurable (f e) := measurable_of_countable _
  have hind : iIndepFun (fun e y => f e (y e)) (Measure.pi μ) :=
    iIndepFun_pi (X := f) (fun e => (hf e).aemeasurable)
  have hm (e : ι) : (∫⁻ y, f e (y e) ∂Measure.pi μ) = M :=
    ((measurePreserving_eval μ e).lintegral_comp (hf e)).trans (edge_moment lam q (p e) t)
  change (∫⁻ y, _ ∂Measure.pi μ) = _
  calc
    _ = ∫⁻ y, ∏ e ∈ s, f e (y e) ∂Measure.pi μ := by
      congr 1 with y
      rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
        (fun _ _ => Real.exp_nonneg _)]
    _ = ∏ e ∈ s, ∫⁻ y, f e (y e) ∂Measure.pi μ :=
      lintegral_prod_eq_prod_lintegral_of_indepFun s _ hind
        (fun e => (hf e).comp (measurable_pi_apply e))
    _ = ∏ _e ∈ s, M := Finset.prod_congr rfl fun e _ => hm e
    _ = _ := by
      dsimp only [M]
      rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 2
      ring

/-! ### Exponential tilting and single-vertex likelihoods -/

private theorem tilt_parameter {q : ℝ} (hq : 0 < q) (hq' : q < 1 / 2) :
    ∃ t : ℝ, 0 < t ∧ q * Real.exp t = √(q * (1 - q)) ∧
      (1 - q) * Real.exp (-t) = √(q * (1 - q)) := by
  have h₁ : 0 < 1 - q := by linarith
  let b := √(q * (1 - q))
  have hb : 0 < b := Real.sqrt_pos.mpr (mul_pos hq h₁)
  have hbsq : b ^ 2 = q * (1 - q) := Real.sq_sqrt (by positivity)
  have hlt : q < b := by nlinarith [mul_pos hq (show 0 < 1 - 2 * q by linarith)]
  refine ⟨Real.log (b / q), Real.log_pos ((lt_div_iff₀ hq).2 (by simpa)), ?_, ?_⟩
  · rw [Real.exp_log (div_pos hb hq)]
    field_simp
    rfl
  · rw [Real.exp_neg, Real.exp_log (div_pos hb hq), inv_div]
    change (1 - q) * (q / b) = b
    field_simp
    nlinarith

private theorem tilt_quadratic {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    Real.exp u + Real.exp (-u) - 2 ≤ 2 * u ^ 2 := by
  have h₁ := Real.exp_bound (x := u) (n := 2) (by simpa [abs_of_nonneg hu]) (by decide)
  have h₂ := Real.exp_bound (x := -u) (n := 2)
    (by simpa [abs_of_nonneg hu]) (by decide)
  norm_num [Finset.sum_range_succ, abs_of_nonneg hu, abs_of_nonpos (neg_nonpos.mpr hu)]
    at h₁ h₂
  nlinarith [le_abs_self (Real.exp u - (1 + u)),
    le_abs_self (Real.exp (-u) - (1 + -u)), sq_nonneg u]

private noncomputable def clippedWeight (t z : ℝ) : ℝ :=
  min 1 (Real.exp (2 * t * z))

private theorem clippedWeight_mem_Icc (t z : ℝ) : clippedWeight t z ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (Real.exp_nonneg _), min_le_left _ _⟩

private theorem exp_tilt_le {t u a : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (z : ℝ) :
    Real.exp (t * z) ≤ Real.exp (t * a) * clippedWeight t z +
      Real.exp (-u * a) * (Real.exp ((t + u) * z) + Real.exp ((t - u) * z)) := by
  by_cases h : z < -a
  · have hc : Real.exp (t * z) ≤ Real.exp (-u * a) * Real.exp ((t - u) * z) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hu (show 0 ≤ -a - z by linarith)]
    linarith [mul_nonneg (Real.exp_nonneg (-u * a)) (Real.exp_nonneg ((t + u) * z)),
      mul_nonneg (Real.exp_nonneg (t * a)) (clippedWeight_mem_Icc t z).1]
  by_cases h' : a < z
  · have hc : Real.exp (t * z) ≤ Real.exp (-u * a) * Real.exp ((t + u) * z) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hu (show 0 ≤ z - a by linarith)]
    linarith [mul_nonneg (Real.exp_nonneg (-u * a)) (Real.exp_nonneg ((t - u) * z)),
      mul_nonneg (Real.exp_nonneg (t * a)) (clippedWeight_mem_Icc t z).1]
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [clippedWeight, mul_min_of_nonneg _ _ (Real.exp_nonneg _), mul_one, le_min_iff]
    constructor
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_gt h') ht)
    · rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg ht (show 0 ≤ a + z by linarith)]

private theorem clipped_mean_lower {ι : Type*} [Fintype ι] (p : ι → Bool) (s : Finset ι)
    (lam : ℝ≥0) (q : unitInterval) {t u : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hu' : u ≤ 1)
    (hbt : (q : ℝ) * Real.exp t = √((q : ℝ) * (1 - q)))
    (hbf : (1 - (q : ℝ)) * Real.exp (-t) = √((q : ℝ) * (1 - q)))
    (hb : √((q : ℝ) * (1 - q)) ≤ 1 / 2) :
    Real.exp (-t * (Real.log 4 / u)) / 2 *
      Real.exp (-(1 - 2 * √((q : ℝ) * (1 - q)) + t * u) * ((lam : ℝ) * s.card)) ≤
    ∫ y, clippedWeight t (∑ e ∈ s, score (p e) (y e).toList)
      ∂Measure.pi (fun e => edgeLaw lam q (p e)) := by
  let μ := Measure.pi (fun e => edgeLaw lam q (p e))
  let Z (y : ι → SampleList Bool) := ∑ e ∈ s, score (p e) (y e).toList
  let D := (lam : ℝ) * (s.card : ℝ)
  let b := √((q : ℝ) * (1 - q))
  let a := u * D + Real.log 4 / u
  let E := ∫ y, clippedWeight t (Z y) ∂μ
  have hE : 0 ≤ E := integral_nonneg (fun y => (clippedWeight_mem_Icc t (Z y)).1)
  have hE' : (∫⁻ y, ENNReal.ofReal (clippedWeight t (Z y)) ∂μ) = ENNReal.ofReal E := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal
    · exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (clippedWeight_mem_Icc t (Z y)).1]
          exact (clippedWeight_mem_Icc t (Z y)).2)
    · exact Filter.Eventually.of_forall fun y => (clippedWeight_mem_Icc t (Z y)).1
  have hmid : bitMoment q t = 2 * b := by unfold bitMoment; rw [hbt, hbf]; ring
  have hside (v : ℝ) : bitMoment q (t + v) = b * (Real.exp v + Real.exp (-v)) := by
    unfold bitMoment
    rw [neg_add, Real.exp_add, Real.exp_add (-t), ← mul_assoc, ← mul_assoc, hbt, hbf]
    ring
  have hs₁ : bitMoment q (t + u) ≤ 2 * b + u ^ 2 := by
    rw [hside]
    nlinarith [mul_nonneg (Real.sqrt_nonneg ((q : ℝ) * (1 - q)))
      (show 0 ≤ 2 * u ^ 2 - (Real.exp u + Real.exp (-u) - 2) by
        linarith [tilt_quadratic hu.le hu']),
      mul_nonneg (show 0 ≤ 1 - 2 * b by linarith) (sq_nonneg u)]
  have hs₂ : bitMoment q (t - u) ≤ 2 * b + u ^ 2 := by
    rw [sub_eq_add_neg, hside, neg_neg, add_comm (Real.exp (-u)), ← hside]
    exact hs₁
  have hint :
      ENNReal.ofReal (Real.exp (D * (2 * b - 1))) ≤ ENNReal.ofReal
        (Real.exp (t * a) * E + Real.exp (-u * a) *
          (Real.exp (D * (bitMoment q (t + u) - 1)) +
            Real.exp (D * (bitMoment q (t - u) - 1)))) := by
    rw [← hmid, ← lintegral_score_sum p s lam q t]
    simp only [ENNReal.ofReal_add (by positivity : 0 ≤ Real.exp (t * a) * E)
      (by positivity : 0 ≤ Real.exp (-u * a) *
        (Real.exp (D * (bitMoment q (t + u) - 1)) +
          Real.exp (D * (bitMoment q (t - u) - 1)))),
      ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    rw [← hE', ← lintegral_score_sum p s lam q (t + u), ← lintegral_score_sum p s lam q (t - u),
      ← lintegral_add_left (measurable_of_countable _),
      ← lintegral_const_mul _ (measurable_of_countable _),
      ← lintegral_const_mul _ (measurable_of_countable _),
      ← lintegral_add_left (measurable_of_countable _)]
    refine lintegral_mono fun y => ?_
    convert ENNReal.ofReal_le_ofReal (exp_tilt_le (a := a) ht.le hu.le (Z y)) using 1
    rw [ENNReal.ofReal_add (by positivity [ (clippedWeight_mem_Icc t (Z y)).1 ])
      (by positivity), ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_add (Real.exp_nonneg _)
        (Real.exp_nonneg _)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity :
    0 ≤ Real.exp (t * a) * E + Real.exp (-u * a) *
      (Real.exp (D * (bitMoment q (t + u) - 1)) +
        Real.exp (D * (bitMoment q (t - u) - 1))))).1 hint
  have htail (v : ℝ) (hv : bitMoment q v ≤ 2 * b + u ^ 2) :
      Real.exp (-u * a) * Real.exp (D * (bitMoment q v - 1)) ≤
        Real.exp (D * (2 * b - 1)) / 4 := by
    rw [← Real.exp_add, ← show Real.exp (Real.log 4) = (4 : ℝ) by
      rw [Real.exp_log (by norm_num)], ← Real.exp_sub, Real.exp_le_exp]
    have hD : 0 ≤ D := by positivity
    have ha : -u * a = -(u ^ 2 * D) - Real.log 4 := by dsimp [a]; field_simp; ring
    rw [ha]
    nlinarith [mul_le_mul_of_nonneg_left hv hD]
  have hf : Real.exp (D * (2 * b - 1)) / 2 ≤ Real.exp (t * a) * E := by
    linarith [htail (t + u) hs₁, htail (t - u) hs₂]
  calc
    _ = (Real.exp (D * (2 * b - 1)) / 2) / Real.exp (t * a) := by
      rw [div_right_comm, ← Real.exp_sub, div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      dsimp [a, D, b]
      ring
    _ ≤ E := (div_le_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm E] using hf)

section

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def star (G : SimpleGraph V) (v : V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => v ∈ (e : Sym2 V)

private theorem mem_star {G : SimpleGraph V} {v : V} {e : G.edgeSet} :
    e ∈ star G v ↔ v ∈ (e : Sym2 V) := by
  classical
  simp [star]

private def starEquiv (G : SimpleGraph V) (v : V) :
    {e : G.edgeSet // e ∈ star G v} ≃ G.incidenceSet v where
  toFun e := ⟨e.1.1, e.1.2, mem_star.mp e.2⟩
  invFun e := ⟨⟨e.1, e.2.1⟩, mem_star.mpr e.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_star (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (star G v).card = G.degree v := by
  rw [← Fintype.card_coe, Fintype.card_congr (starEquiv G v),
    SimpleGraph.card_incidenceSet_eq_degree]

private noncomputable def innerEdges (G : SimpleGraph V) (S : Finset V) (v : V) :
    Finset G.edgeSet :=
  (star G v).filter fun e => ∃ w ∈ S, w ≠ v ∧ w ∈ (e : Sym2 V)

private theorem mem_innerEdges {G : SimpleGraph V} {S : Finset V} {v : V} {e : G.edgeSet} :
    e ∈ innerEdges G S v ↔ e ∈ star G v ∧ ∃ w ∈ S, w ≠ v ∧ w ∈ (e : Sym2 V) := by
  classical
  exact Finset.mem_filter

private noncomputable def outerEdges (G : SimpleGraph V) (S : Finset V) (v : V) :
    Finset G.edgeSet := (star G v) \ innerEdges G S v

private theorem outer_disjoint_inner (G : SimpleGraph V) (S : Finset V) (v : V) :
    Disjoint (outerEdges G S v) (innerEdges G S v) := Finset.sdiff_disjoint

private theorem disjoint_outer {G : SimpleGraph V} {S : Finset V} {v w : V}
    (hw : w ∈ S) (hne : v ≠ w) : Disjoint (outerEdges G S v) (outerEdges G S w) := by
  classical
  refine Finset.disjoint_left.2 fun e he he' => ?_
  have hv := Finset.mem_sdiff.mp he
  have hw' := Finset.mem_sdiff.mp he'
  exact hv.2 (Finset.mem_filter.mpr ⟨hv.1, w, hw, hne.symm, mem_star.mp hw'.1⟩)

private theorem flipParity (G : SimpleGraph V) (X : V → Bool) (v : V) (e : G.edgeSet) :
    edgeParity (Function.update X v (!X v)) e =
      if e ∈ star G v then !(edgeParity X e) else edgeParity X e := by
  classical
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := (show G.Adj i j from he).ne
    simp only [mem_star, Sym2.mem_iff, edgeParity, Sym2.lift_mk]
    by_cases hi : v = i
    · subst i
      simp [Function.update_of_ne hij.symm]
    · by_cases hj : v = j
      · subst j
        simp [hi, Function.update_of_ne (Ne.symm hi)]
      · simp [hi, hj, Function.update_of_ne (Ne.symm hi), Function.update_of_ne (Ne.symm hj)]

private theorem flip_mass_ratio (lam : ℝ≥0) (q : unitInterval) {t : ℝ}
    (hbt : (q : ℝ) * Real.exp t = √((q : ℝ) * (1 - q)))
    (hbf : (1 - (q : ℝ)) * Real.exp (-t) = √((q : ℝ) * (1 - q)))
    (p : Bool) (l : List Bool) :
    poissonSamples lam (noisyBit q p) l * ENNReal.ofReal (Real.exp (2 * t * score p l)) =
      poissonSamples lam (noisyBit q (!p)) l := by
  let q' : unitInterval := ⟨1 - (q : ℝ), sub_nonneg.mpr (unitInterval.le_one q),
    sub_le_self 1 (unitInterval.nonneg q)⟩
  have h₁ : (q : ℝ) * Real.exp (2 * t) = 1 - q := by
    rw [show 2 * t = t + t by ring, Real.exp_add, ← mul_assoc, hbt, ← hbf,
      mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h₂ : (1 - (q : ℝ)) * Real.exp (-(2 * t)) = q := by
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, ← mul_assoc, hbf, ← hbt,
      mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hb (b : Bool) : flipMass q b * ENNReal.ofReal (Real.exp (if b then 2 * t else -(2 * t))) =
      ENNReal.ofReal 1 * flipMass q' b := by
    cases b
    · simp only [flipMass, Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_one, one_mul]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (unitInterval.le_one q)), h₂]
      simp [q']
    · simp only [flipMass, ↓reduceIte, ENNReal.ofReal_one, one_mul]
      rw [← ENNReal.ofReal_mul (unitInterval.nonneg q), h₁]
  have hnoisy : noisyBit q' p = noisyBit q (!p) := by
    ext b
    cases b <;> cases p <;> simp [noisyBit, flipMass, q']
  simpa [hnoisy] using poisson_reweight lam q q' p (2 * t) 1 zero_le_one hb l

private theorem star_ratio (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ≥0)
    (q : unitInterval) {t : ℝ}
    (hbt : (q : ℝ) * Real.exp t = √((q : ℝ) * (1 - q)))
    (hbf : (1 - (q : ℝ)) * Real.exp (-t) = √((q : ℝ) * (1 - q)))
    (X : V → Bool) (v : V) (y : G.edgeSet → SampleList Bool) :
    pairwiseLaw G lam q X {y} *
      ENNReal.ofReal (Real.exp (2 * t * ∑ e ∈ star G v, score (edgeParity X e) (y e).toList)) =
        pairwiseLaw G lam q (Function.update X v (!X v)) {y} := by
  classical
  rw [pairwiseLaw_singleton, pairwiseLaw_singleton, Finset.mul_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  have hp : (∏ e ∈ star G v, ENNReal.ofReal (Real.exp
      (2 * t * score (edgeParity X e) (y e).toList))) =
      ∏ e : G.edgeSet, if e ∈ star G v then ENNReal.ofReal (Real.exp
        (2 * t * score (edgeParity X e) (y e).toList)) else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext e
    simp
  rw [hp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [flipParity]
  split
  · exact flip_mass_ratio lam q hbt hbf _ _
  · exact mul_one _

private noncomputable def outerWeight {G : SimpleGraph V} (S : Finset V) (t : ℝ)
    (X : V → Bool) (v : V) (y : G.edgeSet → SampleList Bool) : ℝ :=
  clippedWeight t (∑ e ∈ outerEdges G S v, score (edgeParity X e) (y e).toList)

private noncomputable def blocked {G : SimpleGraph V} (S : Finset V) (v : V)
    (y : G.edgeSet → SampleList Bool) : ℝ := by
  classical
  exact if ∃ e ∈ innerEdges G S v, (y e).toList ≠ [] then 1 else 0

private theorem blocked_mem_Icc {G : SimpleGraph V} (S : Finset V) (v : V)
    (y : G.edgeSet → SampleList Bool) : blocked S v y ∈ Set.Icc 0 1 := by
  classical
  unfold blocked
  split <;> simp

private theorem clean_weight_le {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V)
    (lam : ℝ≥0) (q : unitInterval) {t : ℝ}
    (hbt : (q : ℝ) * Real.exp t = √((q : ℝ) * (1 - q)))
    (hbf : (1 - (q : ℝ)) * Real.exp (-t) = √((q : ℝ) * (1 - q)))
    (X : V → Bool) (v : V) (y : G.edgeSet → SampleList Bool) :
    ENNReal.ofReal (outerWeight S t X v y * (1 - blocked S v y)) *
      pairwiseLaw G lam q X {y} ≤ pairwiseLaw G lam q (Function.update X v (!X v)) {y} := by
  classical
  unfold blocked
  split
  · simp
  · rename_i h
    have he : ∑ e ∈ star G v, score (edgeParity X e) (y e).toList =
        ∑ e ∈ outerEdges G S v, score (edgeParity X e) (y e).toList := by
      have hsub : innerEdges G S v ⊆ star G v := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hsub]
      dsimp [outerEdges]
      have hsum : ∑ e ∈ innerEdges G S v, score (edgeParity X e) (y e).toList = 0 :=
        Finset.sum_eq_zero fun e he' => by
          have hl : (y e).toList = [] := by
            by_contra hn
            exact h ⟨e, he', hn⟩
          simp [hl, score]
      simp [hsum]
    rw [← star_ratio G lam q hbt hbf, he, mul_comm]
    simp only [sub_zero, mul_one, outerWeight, clippedWeight]
    gcongr
    exact min_le_right _ _

/-! ### Independence and concentration on exterior edges -/

private theorem block_indep {ι : Type*} [Fintype ι]
    (μ : ι → Measure (SampleList Bool)) [∀ i, IsProbabilityMeasure (μ i)]
    {s u : Finset ι} (h : Disjoint s u)
    (f : (s → SampleList Bool) → ℝ) (g : (u → SampleList Bool) → ℝ) :
    IndepFun (fun y : ι → SampleList Bool => f (fun i => y i))
      (fun y : ι → SampleList Bool => g (fun i => y i)) (Measure.pi μ) :=
  ((iIndepFun_pi (μ := μ) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)).indepFun_finset s u h
      (fun i => measurable_pi_apply i)).comp (measurable_of_countable f) (measurable_of_countable g)

private theorem outerWeight_subtype {G : SimpleGraph V} (S : Finset V) (t : ℝ)
    (X : V → Bool) (v : V) :
    (fun y : G.edgeSet → SampleList Bool =>
      clippedWeight t (∑ e : outerEdges G S v, score (edgeParity X e) (y e).toList)) =
        outerWeight S t X v := by
  funext y
  unfold outerWeight
  congr 1
  exact Finset.sum_coe_sort _ (fun e : G.edgeSet => score (edgeParity X e) (y e).toList)

private theorem outerWeight_indep (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (lam : ℝ≥0) (q : unitInterval) (t : ℝ) (X : V → Bool) {v w : V}
    (hw : w ∈ S) (hne : v ≠ w) :
    IndepFun (outerWeight S t X v) (outerWeight S t X w) (pairwiseLaw G lam q X) := by
  classical
  have h := block_indep (fun e : G.edgeSet => edgeLaw lam q (edgeParity X e))
    (disjoint_outer (G := G) hw hne)
    (fun a => clippedWeight t (∑ e : outerEdges G S v, score (edgeParity X e) (a e).toList))
    (fun a => clippedWeight t (∑ e : outerEdges G S w, score (edgeParity X e) (a e).toList))
  rw [outerWeight_subtype, outerWeight_subtype] at h
  exact h

set_option maxHeartbeats 600000 in
-- Elaborating the restrictions of the product law to the two edge sets requires extra reduction.
private theorem outerWeight_indep_blocked (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (lam : ℝ≥0) (q : unitInterval) (t : ℝ) (X : V → Bool) (v : V) :
    IndepFun (outerWeight S t X v) (blocked (G := G) S v) (pairwiseLaw G lam q X) := by
  classical
  have h := block_indep (fun e : G.edgeSet => edgeLaw lam q (edgeParity X e))
    (outer_disjoint_inner G S v)
    (fun a => clippedWeight t (∑ e : outerEdges G S v, score (edgeParity X e) (a e).toList))
    (fun a => if ∃ e, (a e).toList ≠ [] then 1 else 0)
  have hb : (fun y : G.edgeSet → SampleList Bool =>
      if ∃ e : innerEdges G S v, (y e).toList ≠ [] then (1 : ℝ) else 0) =
        blocked (G := G) S v := by
    funext y
    simp [blocked]
  rw [outerWeight_subtype S t X v, hb] at h
  exact h

private theorem blocked_mean_le (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (lam : ℝ≥0) (q : unitInterval) (X : V → Bool) (v : V) :
    (∫ y, blocked (G := G) S v y ∂pairwiseLaw G lam q X) ≤
      (lam : ℝ) * (innerEdges G S v).card := by
  classical
  let μ := pairwiseLaw G lam q X
  let clean : Set (G.edgeSet → SampleList Bool) :=
    (innerEdges G S v : Set G.edgeSet).pi (fun _ => {SampleList.mk []})
  have hc : MeasurableSet clean := (Set.to_countable clean).measurableSet
  have hind : blocked (G := G) S v = cleanᶜ.indicator (1 : (G.edgeSet → SampleList Bool) → ℝ) := by
    ext y
    have h : y ∈ clean ↔ ∀ e ∈ innerEdges G S v, (y e).toList = [] := by
      have hlist (a : SampleList Bool) : a = SampleList.mk [] ↔ a.toList = [] := by
        cases a
        simp
      simp [clean, Set.mem_pi, hlist]
    simp [blocked, h, Set.indicator_apply, not_forall]
  have hmass : μ clean = ENNReal.ofReal (Real.exp (-(lam : ℝ) * (innerEdges G S v).card)) := by
    change Measure.pi (fun e : G.edgeSet => edgeLaw lam q (edgeParity X e)) clean = _
    dsimp only [clean]
    rw [Measure.pi_pi_finset]
    simp_rw [edgeLaw_singleton, poissonSamples_apply, List.length_nil, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, List.map_nil, List.prod_nil, mul_one, Finset.prod_const,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul, mul_comm (-(lam : ℝ))]
  change (∫ y, blocked (G := G) S v y ∂μ) ≤ _
  rw [hind, integral_indicator_one hc.compl, measureReal_compl hc, probReal_univ,
    measureReal_def, hmass, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  linarith [Real.add_one_le_exp (-(lam : ℝ) * (innerEdges G S v).card)]

end

private theorem concentration {Ω ι : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : Finset ι) (A B : ι → Ω → ℝ)
    (hA : ∀ i y, A i y ∈ Set.Icc 0 1) (hB : ∀ i y, B i y ∈ Set.Icc 0 1)
    (hAA : Set.Pairwise (↑S : Set ι) fun i j => IndepFun (A i) (A j) μ)
    (hAB : ∀ i ∈ S, IndepFun (A i) (B i) μ)
    {L η : ℝ} (hL : 0 < L)
    (hmean : L ≤ ∑ i ∈ S, ∫ y, A i y ∂μ)
    (hBlock : ∀ i ∈ S, (∫ y, B i y ∂μ) ≤ η) :
    μ.real {y | (∑ i ∈ S, A i y * (1 - B i y)) < L / 4} ≤ 4 / L + 4 * η := by
  let U (y : Ω) := ∑ i ∈ S, A i y
  let T (y : Ω) := ∑ i ∈ S, A i y * B i y
  let M := ∫ y, U y ∂μ
  have hLp (i : ι) : MemLp (A i) 2 μ :=
    memLp_of_bounded (.of_forall (hA i)) (measurable_of_countable _).aestronglyMeasurable _
  have hU : U = ∑ i ∈ S, A i := by
    ext y
    simp [U, Finset.sum_apply]
  have hLpU : MemLp U 2 μ := hU ▸ memLp_finsetSum' _ (fun i _ => hLp i)
  have hM : M = ∑ i ∈ S, ∫ y, A i y ∂μ :=
    integral_finsetSum S fun i _ => (hLp i).integrable (by norm_num)
  have hLM : L ≤ M := hM ▸ hmean
  have hM₀ : 0 < M := hL.trans_le hLM
  have hvar : variance U μ ≤ M := by
    rw [hU, IndepFun.variance_sum (fun i _ => hLp i) hAA, hM]
    refine Finset.sum_le_sum fun i _ => (variance_le_expectation_sq
      (measurable_of_countable (A i)).aestronglyMeasurable).trans ?_
    have hint : Integrable (A i) μ := (hLp i).integrable (by norm_num)
    refine integral_mono ?_ hint fun y => ?_
    · exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (.of_forall fun y => by
          rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [(hA i y).1, (hA i y).2, mul_nonneg (hA i y).1
            (sub_nonneg.mpr (hA i y).2)])
    · rw [Pi.pow_apply]
      nlinarith [mul_nonneg (hA i y).1 (sub_nonneg.mpr (hA i y).2)]
  have hlow : μ.real {y | U y < M / 2} ≤ 4 / L := by
    have hCheb := meas_ge_le_variance_div_sq hLpU (show 0 < M / 2 by positivity)
    calc
      _ ≤ μ.real {y | M / 2 ≤ |U y - M|} := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro y hy
        have hh := neg_le_abs (U y - M)
        change U y < M / 2 at hy
        change M / 2 ≤ |U y - M|
        linarith
      _ ≤ variance U μ / (M / 2) ^ 2 := by
        change (μ {ω | M / 2 ≤ |U ω - M|}).toReal ≤ _
        have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb
        rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg U μ) (sq_nonneg _))] at hc
      _ ≤ 4 / L := by
        calc
          _ ≤ M / (M / 2) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
          _ = 4 / M := by field_simp; norm_num
          _ ≤ 4 / L := div_le_div_of_nonneg_left (by norm_num) hL hLM
  have hABInt (i : ι) : Integrable (fun y => A i y * B i y) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hA i y).1 (hB i y).1)]
        calc
          _ ≤ 1 * B i y := mul_le_mul_of_nonneg_right (hA i y).2 (hB i y).1
          _ ≤ 1 := by simpa only [one_mul] using (hB i y).2)
  have hTInt : Integrable T μ :=
    integrable_finsetSum S (fun i _ => hABInt i)
  have hT : (∫ y, T y ∂μ) ≤ M * η := by
    rw [show (∫ y, T y ∂μ) = ∑ i ∈ S, ∫ y, A i y * B i y ∂μ from
      integral_finsetSum S (fun i _ => hABInt i), hM, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hm := (hAB i hi).integral_mul_eq_mul_integral
      (measurable_of_countable (A i)).aestronglyMeasurable
      (measurable_of_countable (B i)).aestronglyMeasurable
    rw [show (∫ y, A i y * B i y ∂μ) = _ from hm]
    exact mul_le_mul_of_nonneg_left (hBlock i hi) (integral_nonneg fun y => (hA i y).1)
  have hhigh : μ.real {y | M / 4 ≤ T y} ≤ 4 * η := by
    have hMarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun y => Finset.sum_nonneg fun i _ => mul_nonneg (hA i y).1 (hB i y).1)
      hTInt (M / 4)
    apply le_of_mul_le_mul_left _ (show 0 < M / 4 by positivity)
    convert hMarkov.trans hT using 1
    ring
  refine (measureReal_mono (s₂ := {y | U y < M / 2} ∪ {y | M / 4 ≤ T y})
    ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hlow hhigh))
  intro y hy
  change (∑ i ∈ S, A i y * (1 - B i y)) < L / 4 at hy
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hy
  change U y - T y < L / 4 at hy
  change U y < M / 2 ∨ M / 4 ≤ T y
  by_cases h : U y < M / 2
  · exact Or.inl h
  · right
    linarith

/-! ### Degree and spacing on rings -/

private theorem ring_degree_eq {n r : ℕ} [NeZero n] (v : Fin n) :
    (ringGraph n r).degree v = (ringGraph n r).degree 0 := by
  let f : ringGraph n r ≃g ringGraph n r :=
    { toEquiv := Equiv.addRight v
      map_rel_iff' := by
        intro i j
        change i + v ≠ j + v ∧
          (((i + v - (j + v) : Fin n) : ℕ) ≤ r ∨
            ((j + v - (i + v) : Fin n) : ℕ) ≤ r) ↔
          i ≠ j ∧ (((i - j : Fin n) : ℕ) ≤ r ∨ ((j - i : Fin n) : ℕ) ≤ r)
        simp only [ne_eq, add_left_inj, add_sub_add_right_eq_sub] }
  have h := f.degree_eq (0 : Fin n)
  change (ringGraph n r).degree (0 + v) = (ringGraph n r).degree 0 at h
  rwa [zero_add] at h

private theorem ring_degree_lower {n r : ℕ} [NeZero n] :
    min r (n / 2) ≤ (ringGraph n r).degree (0 : Fin n) := by
  let d := min r (n / 2)
  have hd : d < n := by
    have := NeZero.pos n
    dsimp [d]
    omega
  let f (i : Fin d) : (ringGraph n r).neighborSet (0 : Fin n) :=
    ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by
      change (0 : Fin n) ≠ ⟨i.val + 1, _⟩ ∧
        (((0 - ⟨i.val + 1, _⟩ : Fin n) : ℕ) ≤ r ∨
          ((⟨i.val + 1, _⟩ - 0 : Fin n) : ℕ) ≤ r)
      refine ⟨?_, Or.inr ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        simp at hv
      · rw [sub_zero]
        change i.val + 1 ≤ r
        have := i.isLt
        dsimp [d] at this
        omega⟩
  have h := Fintype.card_le_of_injective f (fun a b he => by
    have hv := congrArg (fun x => (x.val : ℕ)) he
    apply Fin.ext
    simpa [f] using hv)
  simpa only [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] using h

private def spaced (n q : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < n / 2 ∧ q ∣ i.val

private theorem mem_spaced {n q : ℕ} {i : Fin n} :
    i ∈ spaced n q ↔ i.val < n / 2 ∧ q ∣ i.val := by simp [spaced]

private theorem spaced_card {n q k : ℕ} (hq : 0 < q) (hk : q * k ≤ n / 2) :
    k ≤ (spaced n q).card := by
  let f (i : Fin k) : spaced n q :=
    ⟨⟨q * i.val, (Nat.mul_lt_mul_of_pos_left i.isLt hq).trans_le (hk.trans (Nat.div_le_self ..))⟩,
      mem_spaced.mpr ⟨(Nat.mul_lt_mul_of_pos_left i.isLt hq).trans_le hk, dvd_mul_right _ _⟩⟩
  have h := Fintype.card_le_of_injective f (fun a b hab => by
    have hv := congrArg (fun x : spaced n q => x.val.val) hab
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hq hv)
  simpa only [Fintype.card_fin, Fintype.card_coe] using h

private theorem ordered_distance_le {n r : ℕ} {v w : Fin n}
    (hw : w.val < n / 2) (hvw : v < w)
    (ha : (ringGraph n r).Adj v w) : w.val - v.val ≤ min r (n / 2) := by
  have h₁ := Fin.intCast_val_sub_eq_sub_add_ite v w
  have h₂ := Fin.intCast_val_sub_eq_sub_add_ite w v
  rw [ite_eq_right (not_le_of_gt hvw)] at h₁
  rw [ite_eq_left hvw.le] at h₂
  change v.val < w.val at hvw
  change v ≠ w ∧ (((v - w : Fin n) : ℕ) ≤ r ∨ ((w - v : Fin n) : ℕ) ≤ r) at ha
  rcases ha.2 with h | h <;> omega

private theorem spaced_inner_bound {n r q : ℕ}
    {v : Fin n} (hv : v ∈ spaced n q) :
    (innerEdges (ringGraph n r) (spaced n q) v).card ≤ 2 * (min r (n / 2) / q) := by
  classical
  let G := ringGraph n r
  let S := spaced n q
  let I := innerEdges G S v
  let d := min r (n / 2) / q
  have hmem (e : I) : v ∈ (e.val : Sym2 (Fin n)) :=
    mem_star.mp (mem_innerEdges.mp e.2).1
  let f (e : I) := G.incidenceSetEquivNeighborSet v ⟨e.val.val, e.val.2, hmem e⟩
  have heq (e : I) : s(v, (f e).val) = (e.val : Sym2 (Fin n)) := by
    exact congrArg Subtype.val
      ((G.incidenceSetEquivNeighborSet v).symm_apply_apply ⟨e.val.val, e.val.2, hmem e⟩)
  have hf (e : I) : (f e).val ∈ S := by
    obtain ⟨w, hw, hne, hwe⟩ := (mem_innerEdges.mp e.2).2
    rw [← heq e, Sym2.mem_iff] at hwe
    rcases hwe with h | h
    · exact (hne h).elim
    · simpa [← h] using hw
  have hpos (a b : Fin n) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (h : G.Adj a b) :
      0 < (b.val - a.val) / q ∧ (b.val - a.val) / q ≤ d := by
    have hdvd := Nat.dvd_sub (mem_spaced.mp hb).2 (mem_spaced.mp ha).2
    have he := Nat.mul_div_cancel' hdvd
    have hc := ordered_distance_le (mem_spaced.mp hb).1 hab h
    have hab' : a.val < b.val := hab
    refine ⟨?_, Nat.div_le_div_right hc⟩
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at he
    omega
  let target := (Finset.univ : Finset Bool).product (Finset.Icc 1 d)
  let g (e : I) : target :=
    ⟨if h : v < (f e).val then (true, ((f e).val.val - v.val) / q)
      else (false, (v.val - (f e).val.val) / q), by
      have ha : G.Adj v (f e).val := (f e).2
      split
      · rename_i h
        have hh := hpos v (f e).val hv (hf e) h ha
        simp [target, Nat.succ_le_of_lt hh.1, hh.2]
      · rename_i h
        have hlt : (f e).val < v := lt_of_le_of_ne (le_of_not_gt h) ha.ne.symm
        have hh := hpos (f e).val v (hf e) hv hlt ha.symm
        simp [target, Nat.succ_le_of_lt hh.1, hh.2]⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hval : (g a).val = (g b).val := congrArg Subtype.val hab
    suffices h : (f a).val = (f b).val by
      apply Subtype.ext
      apply Subtype.ext
      rw [← heq a, ← heq b, h]
    apply Fin.ext
    have ha : q ∣ (f a).val.val := (mem_spaced.mp (hf a)).2
    have hb : q ∣ (f b).val.val := (mem_spaced.mp (hf b)).2
    have hv' := (mem_spaced.mp hv).2
    dsimp only [g] at hval
    split at hval <;> split at hval
    · rename_i h₁ h₂
      have h := (Prod.mk.inj hval).2
      have ha' := Nat.mul_div_cancel' (Nat.dvd_sub ha hv')
      have hb' := Nat.mul_div_cancel' (Nat.dvd_sub hb hv')
      rw [h] at ha'
      change v.val < (f a).val.val at h₁
      change v.val < (f b).val.val at h₂
      omega
    · cases hval
    · cases hval
    · rename_i h₁ h₂
      have h := (Prod.mk.inj hval).2
      have ha' := Nat.mul_div_cancel' (Nat.dvd_sub hv' ha)
      have hb' := Nat.mul_div_cancel' (Nat.dvd_sub hv' hb)
      rw [h] at ha'
      change ¬v.val < (f a).val.val at h₁
      change ¬v.val < (f b).val.val at h₂
      omega
  have h := Fintype.card_le_of_injective g hg
  rw [Fintype.card_coe, Fintype.card_coe] at h
  simpa [target, Nat.card_Icc] using h

private theorem ring_budget {n r : ℕ} [NeZero n] (lam : ℝ≥0) {q ε : ℝ}
    (hθ₀ : 0 < q) (hθ₁ : q < 1) (hI : 0 < 1 - 2 * √(q * (1 - q)))
    (hm : sampleSize (ringGraph n r) lam < (1 - ε) * ringThreshold n q) :
    ((lam : ℝ) * (ringGraph n r).degree (0 : Fin n)) * (1 - 2 * √(q * (1 - q))) <
      (1 - ε) * Real.log n := by
  have hd := (ringGraph n r).sum_degrees_eq_twice_card_edges
  simp only [ring_degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hd
  have hr : (n : ℝ) * ((ringGraph n r).degree (0 : Fin n) : ℝ) =
      2 * ((ringGraph n r).edgeFinset.card : ℝ) := by exact_mod_cast hd
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  rw [sampleSize, ringThreshold_eq n hθ₀ hθ₁] at hm
  have hc := (lt_div_iff₀ (show 0 < 2 * (1 - 2 * √(q * (1 - q))) by positivity)).mp
    (show (lam : ℝ) * (ringGraph n r).edgeFinset.card <
      (1 - ε) * (n * Real.log n) / (2 * (1 - 2 * √(q * (1 - q)))) by
        simpa [mul_div_assoc] using hm)
  apply lt_of_mul_lt_mul_left _ hn.le
  calc
    _ = ((lam : ℝ) * (ringGraph n r).edgeFinset.card) * (2 * (1 - 2 * √(q * (1 - q)))) := by
      rw [← mul_assoc, mul_left_comm (n : ℝ), hr]
      ring
    _ < _ := by convert hc using 1; ring

/-- The posterior mass of a recovered labelling is small when many one-bit changes
have comparable likelihood. -/
private theorem recovery_bound {V Ω : Type*} [Finite V] [DecidableEq V] [MeasurableSpace Ω]
    [Countable Ω] [MeasurableSingletonClass Ω] (law : (V → Bool) → Measure Ω)
    [∀ X, IsProbabilityMeasure (law X)] (ψ : Ω → V → Bool)
    (S : Finset V) (W : (V → Bool) → V → Ω → ℝ)
    (hW : ∀ X i y, 0 ≤ W X i y)
    (hflip : ∀ X i y, ENNReal.ofReal (W X i y) * law X {y} ≤
      law (Function.update X i (!X i)) {y})
    {K B : ℝ} (hK : 0 < K)
    (hbad : ∀ X, (law X).real {y | (∑ i ∈ S, W X i y) < K} ≤ B) :
    1 - worstCaseError law ψ ≤ B + 2 / K := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Q (y : Ω) := ∑ X : V → Bool, law X {y}
  let good (X : V → Bool) : Set Ω :=
    {y | K ≤ ∑ i ∈ S, W X i y} ∩ {y | RecoversUpToFlip X (ψ y)}
  have hinj (X : V → Bool) : Function.Injective (fun i => Function.update X i (!X i)) := by
    intro i j hij
    by_contra hne
    have he := congrFun hij i
    cases hb : X i <;> simp [Function.update_of_ne hne, hb] at he
  have hpost (X : V → Bool) (y : Ω) (hy : y ∈ good X) :
      ENNReal.ofReal K * law X {y} ≤ Q y := by
    calc
      _ ≤ ENNReal.ofReal (∑ i ∈ S, W X i y) * law X {y} := by
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hy.1) le_rfl
      _ = ∑ i ∈ S, ENNReal.ofReal (W X i y) * law X {y} := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hW X i y), Finset.sum_mul]
      _ ≤ ∑ i ∈ S, law (Function.update X i (!X i)) {y} :=
        Finset.sum_le_sum fun i _ => hflip X i y
      _ ≤ Q y := by
        rw [← Finset.sum_image (f := fun X' => law X' {y}) (s := S) (hinj X).injOn]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hpoint (y : Ω) :
      (∑ X : V → Bool, ENNReal.ofReal K * ((good X).indicator (1 : Ω → ℝ≥0∞) y *
        law X {y})) ≤ 2 * Q y := by
    calc
      _ ≤ ∑ X : V → Bool, ((if X = ψ y then Q y else 0) +
          (if X = flipLabels (ψ y) then Q y else 0)) := by
        refine Finset.sum_le_sum fun X _ => ?_
        by_cases hy : y ∈ good X
        · rcases hy.2 with h | h
          · rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, ite_eq_left h.symm]
            exact (hpost X y hy).trans (le_self_add)
          · have hx : X = flipLabels (ψ y) := by rw [h, flipLabels_flipLabels]
            rw [Set.indicator_of_mem hy, Pi.one_apply, one_mul, ite_eq_left hx]
            exact (hpost X y hy).trans (le_add_self)
        · simp [Set.indicator_of_notMem hy]
      _ = 2 * Q y := by simp [Finset.sum_add_distrib, two_mul]
  have hQ : (∑' y : Ω, Q y) = (Fintype.card (V → Bool) : ℝ≥0∞) := by
    have hp (X : V → Bool) : (∑' y : Ω, law X {y}) = 1 := by
      calc
        _ = ∫⁻ _y, (1 : ℝ≥0∞) ∂law X := by rw [lintegral_countable']; simp
        _ = 1 := by simp
    simp_rw [Q, ← tsum_fintype (L := SummationFilter.unconditional _)]
    rw [tsum_comm]
    simp [hp]
  have hm (X : V → Bool) : law X (good X) =
      ∑' y, (good X).indicator (1 : Ω → ℝ≥0∞) y * law X {y} := by
    rw [← lintegral_countable', lintegral_indicator_one (Set.to_countable _).measurableSet]
  have hsum : ENNReal.ofReal K * (∑ X : V → Bool, law X (good X)) ≤
      2 * (Fintype.card (V → Bool) : ℝ≥0∞) := by
    rw [← hQ, Finset.mul_sum]
    simp_rw [hm, ← ENNReal.tsum_mul_left]
    rw [← tsum_fintype (L := SummationFilter.unconditional _), tsum_comm]
    exact tsum_le_tsum fun y => by simpa only [tsum_fintype] using hpoint y
  have hr : K * (∑ X : V → Bool, (law X).real (good X)) ≤
      2 * (Fintype.card (V → Bool) : ℝ) := by
    have hfin (X : V → Bool) : law X (good X) ≠ ∞ := measure_ne_top _ _
    have hb := ENNReal.toReal_mono (by finiteness) hsum
    simpa [ENNReal.toReal_mul, ENNReal.toReal_sum (fun X _ => hfin X),
      ENNReal.toReal_ofReal hK.le, measureReal_def] using hb
  have hgain (X : V → Bool) : 1 - worstCaseError law ψ - B ≤ (law X).real (good X) := by
    let recovery : Set Ω := {y | RecoversUpToFlip X (ψ y)}
    let bad : Set Ω := {y | (∑ i ∈ S, W X i y) < K}
    have hrec : (law X).real recovery = 1 - errorProb law ψ X := by
      have hm : MeasurableSet recoveryᶜ := (Set.to_countable _).measurableSet
      rw [show recovery = recoveryᶜᶜ by simp, measureReal_compl hm, probReal_univ]
      rfl
    have hsub : recovery ⊆ good X ∪ bad := by
      intro y hy
      by_cases hh : K ≤ ∑ i ∈ S, W X i y
      · exact Or.inl ⟨hh, hy⟩
      · exact Or.inr (lt_of_not_ge hh)
    have h := (measureReal_mono (μ := law X) hsub (measure_ne_top _ _)).trans
      (measureReal_union_le (μ := law X) (good X) bad)
    rw [hrec] at h
    linarith [errorProb_le_worstCaseError (law := law) ψ X, hbad X]
  have hCard : 0 < (Fintype.card (V → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := V → Bool)
  have hall : (Fintype.card (V → Bool) : ℝ) * (1 - worstCaseError law ψ - B) ≤
      ∑ X : V → Bool, (law X).real (good X) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (V → Bool))) (fun X _ => hgain X)
  have hh := (mul_le_mul_of_nonneg_left hall hK.le).trans hr
  have hcancel : K * (1 - worstCaseError law ψ - B) ≤ 2 := by
    apply le_of_mul_le_mul_left _ hCard
    linarith only [show (Fintype.card (V → Bool) : ℝ) *
        (K * (1 - worstCaseError law ψ - B)) ≤ 2 * (Fintype.card (V → Bool) : ℝ) from
      (mul_left_comm K _ _).symm ▸ hh]
  have hdiv : 1 - worstCaseError law ψ - B ≤ 2 / K :=
    (le_div_iff₀ hK).mpr (by rwa [mul_comm])
  linarith

/-- **Converse of the information limit on rings.** Fix an error rate `θ` with `0 < θ < 1/2`,
`ε > 0`, locality radii `r n` and sampling rates `λ n ≥ 0`. If eventually the expected sample
size `m = λ |E(R_r)|` of the ring `ringGraph n (r n)` is less than `(1 - ε) m*`, with
`m* = ringThreshold n θ = n log n / (2 (1 - e^{-KL(1/2 ‖ θ)}))`, then for every sequence of
estimators `ψ n` the worst-case error probability `P_e(ψ n)` tends to `1`.

Source: Chen, Kamath, Suh and Tse, "Community Recovery in Graphs with Locality", ICML 2016;
arXiv:1602.03828, Theorem 1 (converse part), equation (6). -/
public theorem ringGraph_worstCaseError_tendsto_one {θ : unitInterval} (hθ₀ : 0 < (θ : ℝ))
    (hθ₁ : (θ : ℝ) < 1 / 2) {ε : ℝ} (hε : 0 < ε) (r : ℕ → ℕ) (lam : ℕ → ℝ≥0)
    (hm : ∀ᶠ n in atTop, sampleSize (ringGraph n (r n)) (lam n) < (1 - ε) * ringThreshold n θ)
    (ψ : ∀ n : ℕ, ((ringGraph n (r n)).edgeSet → SampleList Bool) → Fin n → Bool) :
    Tendsto (fun n => worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ) (ψ n))
      atTop (𝓝 1)
    := by
  classical
  have hθ₂ : (θ : ℝ) < 1 := by linarith
  obtain ⟨t, ht, hbt, hbf⟩ := tilt_parameter hθ₀ hθ₁
  let I := 1 - 2 * √((θ : ℝ) * (1 - θ))
  have hb : √((θ : ℝ) * (1 - θ)) < 1 / 2 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hθ₁.ne)]
  have hI : 0 < I := by dsimp [I]; linarith
  have hε₁ : ε < 1 := by
    obtain ⟨n, hmn, hn⟩ := (hm.and (eventually_ge_atTop 2)).exists
    have hpos := ringThreshold_pos hn hθ₀ hθ₂ hθ₁.ne
    have hs : 0 ≤ sampleSize (ringGraph n (r n)) (lam n) := by
      unfold sampleSize
      positivity
    have := pos_of_mul_pos_left (hs.trans_lt hmn) hpos.le
    linarith
  let δ := ε / 4
  have hδ : 0 < δ := by positivity
  have hδ' : 0 < 1 - δ := by dsimp [δ]; linarith
  let u := min 1 (I * δ / t)
  have hu : 0 < u := lt_min zero_lt_one (by positivity)
  have hu₁ : u ≤ 1 := min_le_left _ _
  have hut : t * u ≤ I * δ := by
    have hh : u ≤ I * δ / t := min_le_right _ _
    exact (mul_comm u t) ▸ (le_div_iff₀ ht).mp hh
  let c := Real.exp (-t * (Real.log 4 / u)) / 2
  have hc : 0 < c := by positivity
  let L (n : ℕ) := (c / 4) * (n : ℝ) ^ δ
  let η (n : ℕ) := (4 / I) * (Real.log n / (n : ℝ) ^ δ)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hpow' : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - δ)) atTop atTop :=
    (tendsto_rpow_atTop hδ').comp tendsto_natCast_atTop_atTop
  have hfinite : ∀ᶠ n in atTop,
      1 - worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ) (ψ n) ≤
        4 / L n + 4 * η n + 2 / (L n / 4) := by
    filter_upwards [hm, eventually_ge_atTop 2, hpow.eventually (eventually_ge_atTop 2),
      hpow'.eventually (eventually_ge_atTop 4)] with n hmn hn hp hp'
    let _ : NeZero n := ⟨by omega⟩
    let G := ringGraph n (r n)
    let d := G.degree (0 : Fin n)
    let D := (lam n : ℝ) * d
    let x := (n : ℝ) ^ δ
    let z := (n : ℝ) ^ (1 - δ)
    let q := ⌊x⌋₊
    let k := ⌊z / 2⌋₊
    let S := spaced n q
    have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
    have hQ : x / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ x := by
      have h₀ := Nat.lt_floor_add_one x
      exact ⟨by nlinarith, Nat.floor_le (by positivity)⟩
    have hk : z / 4 ≤ (k : ℝ) ∧ (k : ℝ) ≤ z / 2 := by
      have h₀ := Nat.lt_floor_add_one (z / 2)
      exact ⟨by nlinarith, Nat.floor_le (by positivity)⟩
    have hqR : 0 < (q : ℝ) := by linarith [hQ.1]
    have hq : 0 < q := by exact_mod_cast hqR
    have hxz : x * z = n := by
      dsimp [x, z]
      rw [← Real.rpow_add hn₀, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    have hqk : q * k ≤ n / 2 := by
      have h₀ : (q : ℝ) * k ≤ (n : ℝ) / 2 := by
        calc
          _ ≤ x * (z / 2) := mul_le_mul hQ.2 hk.2 (by positivity) (by positivity)
          _ = _ := by linarith only [hxz]
      have h₁ : 2 * (q * k) ≤ n := by exact_mod_cast (show
        (2 : ℝ) * ((q : ℝ) * k) ≤ (n : ℝ) by linarith)
      omega
    have hS : z / 4 ≤ (S.card : ℝ) :=
      hk.1.trans (by exact_mod_cast spaced_card hq hqk)
    have hL : 0 < L n := by dsimp [L]; positivity
    have hD : 0 ≤ D := by positivity
    have hbudget : D * I ≤ (1 - ε) * Real.log n :=
      (ring_budget (lam n) hθ₀ hθ₂ hI hmn).le
    have hDlog : D ≤ Real.log n / I := by
      apply (le_div_iff₀ hI).mpr
      linarith [mul_nonneg hε.le hlog]
    have hrate (i : Fin n) (hi : i ∈ S) :
        (lam n : ℝ) * (innerEdges G S i).card ≤ η n := by
      have h₀ : (innerEdges G S i).card * q ≤ 2 * d := by
        calc
          _ ≤ (2 * (min (r n) (n / 2) / q)) * q :=
            Nat.mul_le_mul_right _ (spaced_inner_bound hi)
          _ ≤ 2 * d := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans ring_degree_lower)
      have h₁ : ((innerEdges G S i).card : ℝ) * q ≤ 2 * d := by exact_mod_cast h₀
      have h₂ : (lam n : ℝ) * (innerEdges G S i).card ≤ 2 * D / q := by
        apply (le_div_iff₀ hqR).mpr
        dsimp [D]
        linarith only [mul_le_mul_of_nonneg_left h₁ (NNReal.coe_nonneg (lam n))]
      calc
        _ ≤ 2 * D / q := h₂
        _ ≤ 2 * D / (x / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hQ.1
        _ ≤ η n := by
          dsimp [η]
          change 2 * D / (x / 2) ≤ (4 / I) * (Real.log n / x)
          have hx : 0 < x := by linarith
          field_simp
          linarith only [mul_le_mul_of_nonneg_right hDlog hI.le,
            div_mul_cancel₀ (Real.log n) hI.ne']
    have hweight (X : Fin n → Bool) (i : Fin n) :
        c * (n : ℝ) ^ (-(1 - ε / 2)) ≤
          ∫ y, outerWeight (G := G) S t X i y ∂pairwiseLaw G (lam n) θ X := by
      have hcard : (outerEdges G S i).card ≤ d :=
        (Finset.card_le_card Finset.sdiff_subset).trans_eq
          ((card_star G i).trans (ring_degree_eq i))
      have hlocal : (I + t * u) * ((lam n : ℝ) * (outerEdges G S i).card) ≤
          (1 - ε / 2) * Real.log n := by
        calc
          _ ≤ (I + I * δ) * D := by
            refine mul_le_mul (add_le_add_right hut _) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (NNReal.coe_nonneg _)
          _ = (1 + δ) * (D * I) := by ring
          _ ≤ (1 + δ) * ((1 - ε) * Real.log n) :=
            mul_le_mul_of_nonneg_left hbudget (by positivity)
          _ ≤ _ := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hlog
            dsimp [δ]
            nlinarith [sq_nonneg ε]
      have hh := clipped_mean_lower (fun e : G.edgeSet => edgeParity X e) (outerEdges G S i)
        (lam n) θ ht hu hu₁ hbt hbf hb.le
      change c * Real.exp (-(I + t * u) * ((lam n : ℝ) * (outerEdges G S i).card)) ≤
        ∫ y, outerWeight S t X i y ∂pairwiseLaw G (lam n) θ X at hh
      refine le_trans ?_ hh
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [Real.rpow_def_of_pos hn₀, Real.exp_le_exp]
      linarith
    have hmean (X : Fin n → Bool) : L n ≤
        ∑ i ∈ S, ∫ y, outerWeight (G := G) S t X i y ∂pairwiseLaw G (lam n) θ X := by
      calc
        _ = (z / 4) * (c * (n : ℝ) ^ (-(1 - ε / 2))) := by
          dsimp [L, z]
          rw [show ((n : ℝ) ^ (1 - δ) / 4) * (c * (n : ℝ) ^ (-(1 - ε / 2))) =
            (c / 4) * ((n : ℝ) ^ (1 - δ) * (n : ℝ) ^ (-(1 - ε / 2))) by ring,
            ← Real.rpow_add hn₀, show 1 - δ + -(1 - ε / 2) = δ by dsimp [δ]; ring]
        _ ≤ (S.card : ℝ) * (c * (n : ℝ) ^ (-(1 - ε / 2))) :=
          mul_le_mul_of_nonneg_right hS (by positivity)
        _ ≤ _ := by
          simpa only [Finset.sum_const, nsmul_eq_mul] using
            Finset.sum_le_sum (s := S) (fun i _ => hweight X i)
    refine recovery_bound (pairwiseLaw G (lam n) θ) (ψ n) S
      (fun X i y => outerWeight S t X i y * (1 - blocked S i y)) ?_
      (clean_weight_le S (lam n) θ hbt hbf) (by positivity : 0 < L n / 4) ?_
    · intro X i y
      exact mul_nonneg (clippedWeight_mem_Icc _ _).1
        (sub_nonneg.mpr (blocked_mem_Icc S i y).2)
    · intro X
      exact concentration S (outerWeight S t X) (blocked S)
        (fun _ _ => clippedWeight_mem_Icc _ _) (blocked_mem_Icc S)
        (fun _ _ j hj hij => outerWeight_indep G S (lam n) θ t X hj hij)
        (fun i _ => outerWeight_indep_blocked G S (lam n) θ t X i) hL (hmean X)
        (fun i hi => (blocked_mean_le G S (lam n) θ X i).trans (hrate i hi))
  have hLtop : Tendsto L atTop atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < c / 4) hpow
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa [η] using (((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (4 / I))
  have hLinv : Tendsto (fun n => (L n)⁻¹) atTop (𝓝 0) := hLtop.inv_tendsto_atTop
  have hl : Tendsto (fun n => 4 / L n + 4 * η n + 2 / (L n / 4)) atTop (𝓝 0) := by
    have hh := ((hLinv.const_mul 4).add (hη.const_mul 4)).add (hLinv.const_mul 8)
    convert hh using 1
    · ext n
      rw [div_eq_mul_inv, div_eq_mul_inv (2 : ℝ), inv_div]
      ring
    · simp
  have hzero : Tendsto
      (fun n => 1 - worstCaseError (pairwiseLaw (ringGraph n (r n)) (lam n) θ) (ψ n))
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (worstCaseError_mem_Icc (ψ n)).2)
      hfinite hl
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

end WantedExt.Biology.ComputationalBiology.CommunityRecoveryLocalityWanted

end
