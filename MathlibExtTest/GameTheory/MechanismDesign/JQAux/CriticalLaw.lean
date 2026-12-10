/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQAux.CriticalLaw
import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import MathlibExt.GameTheory.MechanismDesign.TriangularValueLaw
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Lemma 11 for value laws: an inhabited instance, the atom boundary and controls

The laws are value laws `valueLaw (fun q => b + m q)` of affine revenue curves
(`RevenueCurveLaw`), with raw curve `b + m q` on `(0, 1]` and right limit `b` at `0`, and a
triangular law (`TriangularValueLaw`).

* **Every hypothesis holds.** The special buyer of curve `1 - q` (`r₀ = 1`, left CDF
  `p / (p + 1)`) and one ordinary buyer of curve `1/10 + (5/2) q`, whose left CDF is
  `1 - (1/10)/(p - 5/2)` above `13/5`. At `β = 5`: the receipt is `5 (1 - (5/6)(24/25)) = 1`; the
  receipt has derivative `0` at `5` (computed from the product formula, which holds on the open
  set `p > 13/5`); the tail holds with `a = 5/2 > 1`, `b = 1/10`; the endpoint is the right limit
  `1/10 > 0` and the chord to `u = 1` has slope `5/2 > 1 + r₀ = 2`. The theorem gives
  `1/√3 < 1`. The instance is not feasible for Program (P0): the receipt at `p = 2` is `2`, so `5`
  is not the source's `β`. Whether a feasible critical instance exists is not tested here.
* **The data of the proof.** For this instance the tail intercept is the right limit of the
  curve, the tail slope exceeds `1 + r₀` strictly, and `F(β) = 24/25 = 1 - b/(β - a)`.
* **An atom at `β` breaks right-continuity.** The special buyer of curve `1 - q` and the
  triangular law with top value `3` and scale `3/8` have receipt `1` at `β = 3`, the ordinary
  buyer's left CDF `8/9 < 1` at `3` and `1` above `3` (the tail with `b = 0`), but the receipt is
  `p/(p + 1) → 3/4` from the right, so no right derivative exists at `3`. In the proof this is the
  case `bᵢ = 0` that the derivative hypothesis excludes.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.JQAux.CriticalLaw

open MeasureTheory Set Filter Topology Real
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
open MathlibExt.GameTheory.MechanismDesign.JQAux

/-! ### Affine revenue curves and their value laws -/

section Affine

variable {b m : ℝ}

private lemma affine_concave : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => b + m * q) :=
  ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq (by
    simp only [smul_eq_mul]
    have : t = 1 - s := by linarith
    subst this; ring)⟩

private lemma affine_cont : ContinuousOn (fun q : ℝ => b + m * q) (Icc 0 1) :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousOn

private lemma sellQuantile_affine (hb : 0 ≤ b) (v : ℝ) :
    sellQuantile (fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  split_ifs with hv
  · have hs : sellSet (fun q => b + m * q) v = Icc 0 1 := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · exact fun h => h.1
      · intro hq
        refine ⟨hq, ?_⟩
        nlinarith [hq.1, hq.2]
    rw [sellQuantile, hs, csSup_Icc zero_le_one]
  · push Not at hv
    have hvm : 0 < v - m := by linarith
    have hs : sellSet (fun q => b + m * q) v = Icc 0 (b / (v - m)) := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨hq0, _⟩, h⟩
        exact ⟨hq0, by rw [le_div_iff₀ hvm]; linarith⟩
      · rintro ⟨hq0, h⟩
        have hb1 : b / (v - m) ≤ 1 := by rw [div_le_one hvm]; linarith
        have hq1 : q ≤ 1 := h.trans hb1
        rw [le_div_iff₀ hvm] at h
        exact ⟨⟨hq0, hq1⟩, by linarith⟩
    rw [sellQuantile, hs, csSup_Icc (div_nonneg hb hvm.le)]

private lemma acceptProb_affine (hb : 0 ≤ b) (v : ℝ) :
    acceptProb (valueLaw fun q => b + m * q) v = if v ≤ b + m then 1 else b / (v - m) := by
  rw [acceptProb, valueLaw_real_Ici affine_concave affine_cont (by simpa using hb),
    sellQuantile_affine hb]

private lemma real_Iio_affine (hb : 0 ≤ b) (v : ℝ) :
    (valueLaw fun q => b + m * q).real (Iio v) = 1 - if v ≤ b + m then 1 else b / (v - m) := by
  rw [valueLaw_real_Iio affine_concave affine_cont (by simpa using hb), sellQuantile_affine hb]

private lemma support_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    (valueLaw fun q => b + m * q) (Iio 0) = 0 := by
  have h := real_Iio_affine (m := m) hb 0
  simp only [hbm, ↓reduceIte, sub_self] at h
  rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h

private lemma quantilePrice_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : quantilePrice (valueLaw fun q => b + m * q) q = m + b / q := by
  have hq0 := hq.1
  have hbq : b ≤ b / q := by rw [le_div_iff₀ hq0]; nlinarith [hq.2]
  have hs : {v | q ≤ acceptProb (valueLaw fun q => b + m * q) v} = Iic (m + b / q) := by
    ext v
    simp only [mem_ofPred_eq, mem_Iic, acceptProb_affine hb]
    split_ifs with hv
    · simp only [hq.2, true_iff]; linarith
    · push Not at hv
      have hvm : 0 < v - m := by linarith
      rw [le_div_iff₀ hvm]
      constructor
      · intro h
        rw [le_div_iff₀ hq0] at hbq
        have : v - m ≤ b / q := by rw [le_div_iff₀ hq0]; linarith
        linarith
      · intro h
        have : v - m ≤ b / q := by linarith
        rw [le_div_iff₀ hq0] at this
        linarith
  rw [quantilePrice, hs, csSup_Iic]

private lemma revenueCurve_affine (hb : 0 ≤ b) {q : ℝ}
    (hq : q ∈ Ioc (0 : ℝ) 1) : revenueCurve (valueLaw fun q => b + m * q) q = b + m * q := by
  rw [revenueCurve, quantilePrice_affine hb hq]
  field_simp [hq.1.ne']
  ring

private lemma isRegular_affine (hb : 0 ≤ b) :
    IsRegular (valueLaw fun q => b + m * q) :=
  (affine_concave.subset Ioc_subset_Icc_self (convex_Ioc 0 1)).congr
    fun _ hq => (revenueCurve_affine hb hq).symm

private lemma nonneg_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (valueLaw fun q => b + m * q) x := fun x hx => by
  rw [revenueCurve_affine hb hx]; nlinarith [hx.1, hx.2]

private lemma limitAtZero_affine (hb : 0 ≤ b) (hbm : 0 ≤ b + m) :
    limitAtZero (revenueCurve (valueLaw fun q => b + m * q)) = b := by
  have h1 := tendsto_limitAtZero (isRegular_affine hb) (nonneg_affine hb hbm)
  have h2 : Tendsto (fun q : ℝ => b + m * q) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun q : ℝ => b + m * q) (𝓝 0) (𝓝 (b + m * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  exact (revenueCurve_affine hb ⟨hq.1, hq.2.le⟩).symm

end Affine

/-- The equal-revenue special buyer of curve `1 - q`. -/
private noncomputable abbrev er : Measure ℝ := valueLaw fun q => 1 + (-1) * q
/-- The ordinary buyer of curve `1/10 + (5/2) q`. -/
private noncomputable abbrev tl : Measure ℝ := valueLaw fun q => 1 / 10 + 5 / 2 * q

private lemma real_Iio_er {p : ℝ} (hp : 0 < p) : er.real (Iio p) = p / (p + 1) := by
  rw [real_Iio_affine zero_le_one]
  simp only [show ¬ p ≤ 1 + -1 by linarith, ↓reduceIte, sub_neg_eq_add]
  have : p + 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma real_Iio_tl {p : ℝ} (hp : 13 / 5 < p) :
    tl.real (Iio p) = 1 - 1 / 10 / (p - 5 / 2) := by
  rw [real_Iio_affine (by norm_num)]
  simp only [show ¬ p ≤ 1 / 10 + 5 / 2 by linarith, ↓reduceIte]

/-! ### Every hypothesis holds -/

private noncomputable def laws : Fin 2 → Measure ℝ := Fin.cons er fun _ => tl

private instance : ∀ i, IsProbabilityMeasure (laws i) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [laws, Fin.cons_zero, Fin.cons_succ] <;>
    infer_instance

/-- The receipt above `13/5`. -/
private noncomputable def g (p : ℝ) : ℝ := p * (1 - p / (p + 1) * (1 - 1 / 10 / (p - 5 / 2)))

private lemma receipt_eq {p : ℝ} (hp : 13 / 5 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi laws = g p := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two, show laws 0 = er from rfl,
    show laws 1 = tl from rfl, real_Iio_er (by linarith), real_Iio_tl hp, g]

private lemma g_hasDerivAt : HasDerivAt g 0 5 := by
  have h1 : HasDerivAt (fun p : ℝ => p / (p + 1)) ((1 * (5 + 1) - 5 * 1) / (5 + 1) ^ 2) 5 :=
    (hasDerivAt_id' 5).div ((hasDerivAt_id' 5).add_const 1) (by norm_num)
  have h2 : HasDerivAt (fun p : ℝ => 1 - 1 / 10 / (p - 5 / 2))
      (-((0 * (5 - 5 / 2) - 1 / 10 * 1) / (5 - 5 / 2) ^ 2)) 5 :=
    ((hasDerivAt_const 5 (1 / 10 : ℝ)).div ((hasDerivAt_id' 5).sub_const (5 / 2))
      (by norm_num)).const_sub 1
  have hg := (hasDerivAt_id' 5).fun_mul ((hasDerivAt_const 5 (1 : ℝ)).fun_sub (h1.fun_mul h2))
  unfold g
  convert hg using 1
  norm_num

/-- **The theorem on an instance where every hypothesis holds.** -/
example : 1 / √3 < (1 : ℝ) := by
  have hnn : (0 : ℝ) ≤ 1 / 10 := by norm_num
  refine inv_sqrt_three_lt_of_critical_receipt laws zero_le_one (fun p hp => real_Iio_er hp)
    (fun _ => support_affine hnn (by norm_num)) (fun _ => isRegular_affine hnn)
    (fun _ _ => ⟨1, ⟨one_pos, le_rfl⟩, ?_⟩) (β := 5) (by norm_num) ?_
    (fun _ _ => ⟨5 / 2, by norm_num, 1 / 10, hnn, fun p hp => real_Iio_tl (by linarith)⟩) ?_
  · change 1 + 1 < (revenueCurve tl 1 - limitAtZero (revenueCurve tl)) / 1
    rw [limitAtZero_affine (m := 5 / 2) hnn (by norm_num),
      revenueCurve_affine (m := 5 / 2) hnn ⟨one_pos, le_rfl⟩]
    norm_num
  · rw [receipt_eq (by norm_num), g]; norm_num
  · refine (g_hasDerivAt.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Ioi_mem_nhds (show (13 / 5 : ℝ) < 5 by norm_num)] with p hp
    exact receipt_eq hp

-- The data of the proof for this instance: `F(5) = 24/25 = 1 - b/(β - a)`, the right limit of the
-- curve is the tail intercept `1/10`, and the tail slope `5/2` exceeds `1 + r₀ = 2`.
example : tl.real (Iio 5) = 24 / 25 ∧ (24 / 25 : ℝ) = 1 - (1 / 10) / (5 - 5 / 2) ∧
    limitAtZero (revenueCurve tl) = 1 / 10 ∧ (1 + 1 : ℝ) < 5 / 2 := by
  refine ⟨by rw [real_Iio_tl (by norm_num)]; norm_num, by norm_num,
    limitAtZero_affine (by norm_num) (by norm_num), by norm_num⟩

-- Not feasible for Program (P0): the receipt at `p = 2` is `2 > 1`.
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi laws = 2 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two, show laws 0 = er from rfl,
    show laws 1 = tl from rfl, real_Iio_affine (by norm_num), real_Iio_affine (by norm_num)]
  simp only [show (2 : ℝ) ≤ 1 / 10 + 5 / 2 by norm_num, ↓reduceIte]
  norm_num

/-! ### An atom at `β` breaks right-continuity -/

/-- The triangular law with top value `3` and scale `3/8` (atom `1/9` at `3`). -/
private noncomputable def θ : TriParam := ⟨3, 3 / 8, by norm_num, by norm_num⟩

private noncomputable def atomLaws : Fin 2 → Measure ℝ := Fin.cons er fun _ => triLaw θ

private instance : ∀ i, IsProbabilityMeasure (atomLaws i) := fun i => by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [atomLaws, Fin.cons_zero, Fin.cons_succ] <;>
    infer_instance

private lemma tri_Iio {p : ℝ} (hp : 0 < p) :
    (triLaw θ).real (Iio p) = 1 / (1 + if p ≤ 3 then 3 / 8 / p else 0) := by
  rw [measureReal_def, triLaw_Iio_toReal θ hp]; rfl

private lemma atom_receipt {p : ℝ} (hp : 0 < p) :
    ∫ v, anonymousReceipt p v ∂Measure.pi atomLaws =
      p * (1 - p / (p + 1) * (1 / (1 + if p ≤ 3 then 3 / 8 / p else 0))) := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_two, show atomLaws 0 = er from rfl,
    show atomLaws 1 = triLaw θ from rfl, real_Iio_er hp, tri_Iio hp]

-- The receipt at `3` is `1`; the ordinary buyer's left CDF is `8/9 < 1` at `3` and `1` above, so
-- the tail hypothesis holds with `b = 0`; but no right derivative exists at `3`.
example : ∫ v, anonymousReceipt 3 v ∂Measure.pi atomLaws = 1 ∧ (triLaw θ).real (Iio 3) = 8 / 9 ∧
    (∀ p > (3 : ℝ), (triLaw θ).real (Iio p) = 1 - 0 / (p - 2)) ∧
    ∀ D, ¬ HasDerivWithinAt (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi atomLaws) D
      (Ici 3) 3 := by
  refine ⟨?_, ?_, fun p hp => ?_, fun D hD => ?_⟩
  · rw [atom_receipt (by norm_num)]; norm_num
  · rw [tri_Iio (by norm_num)]; norm_num
  · rw [tri_Iio (by linarith)]; simp [show ¬ p ≤ 3 by linarith]
  · have hc := hD.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono (3 : ℝ) Ioi_subset_Ici_self)
    rw [atom_receipt (by norm_num)] at hc
    have h1 : Tendsto (fun p : ℝ => p / (p + 1)) (𝓝[>] 3) (𝓝 (3 / (3 + 1))) :=
      (((continuous_id.tendsto 3).div ((continuous_id.tendsto 3).add tendsto_const_nhds)
        (by norm_num)).mono_left nhdsWithin_le_nhds)
    have h2 : Tendsto (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi atomLaws) (𝓝[>] 3)
        (𝓝 (3 / (3 + 1))) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 3 < p)
      rw [atom_receipt (by linarith)]
      simp only [show ¬ p ≤ 3 by linarith, ↓reduceIte, add_zero, div_one, mul_one]
      have : p + 1 ≠ 0 := by linarith
      field_simp
      ring
    have := tendsto_nhds_unique hc h2
    norm_num at this

/-! ### Axiom guards -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.JQAux.inv_sqrt_three_lt_of_critical_receipt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_sqrt_three_lt_of_critical_receipt

end MathlibExtTest.GameTheory.MechanismDesign.JQAux.CriticalLaw
