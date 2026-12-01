/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Solid angles of cones

Let `E` be a finite-dimensional real inner product space with its volume (Haar) measure. The
**normalised solid angle** `solidAngle D` of a set `D ⊆ E` is the proportion of the unit sphere
occupied by the unit vectors lying in `D`, measured with Mathlib's sphere measure
`MeasureTheory.Measure.toSphere` (the cone measure: for measurable `A`, `toSphere A` is `finrank E`
times the volume of the union of the open segments from `0` to the points of `A`):
`solidAngle D = toSphere {u ∈ S | u ∈ D} / toSphere S`, `S` the unit sphere.

A set `D` is a *cone at the origin* (`IsConeAtOrigin D`) when `t • v ∈ D ↔ v ∈ D` for every
`t > 0`. For a measurable cone `D` in a nontrivial space we prove:

* `solidAngle_eq_volume_ratio`: for every `r > 0`,
  `solidAngle D = volume (D ∩ ball 0 r) / volume (ball 0 r)`, the definition of the solid angle
  as a ratio of volumes;
* `solidAngle_eq_gaussian_ratio`: `solidAngle D` is the ratio of the Gaussian masses
  `∫⁻ v in D, exp (-‖v‖²)` of `D` and of `E` (`gaussianMass`);
* `solidAngle_nonneg_le_one`, `solidAngle_univ`, `solidAngle_empty`;
* `solidAngle_image_linearIsometryEquiv`: solid angles are invariant under linear isometric
  equivalences of `E`;
* `solidAngle_productCone`: for a submodule `K`, the cone `Kᗮ.orthogonalProjectionOnto ⁻¹' W` of
  vectors whose orthogonal projection to `Kᗮ` lies in a measurable cone `W` in a nontrivial `Kᗮ`
  has the solid angle of `W` in `Kᗮ`.

## Main declarations

* `MathlibExt.solidAngle`, `MathlibExt.IsConeAtOrigin`, `MathlibExt.gaussianMass`.
* `MathlibExt.solidAngle_eq_volume_ratio`, `MathlibExt.solidAngle_eq_gaussian_ratio`.
* `MathlibExt.solidAngle_image_linearIsometryEquiv`, `MathlibExt.solidAngle_productCone`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  §11.1 (solid angles as ratios of volumes).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Topology Metric Filter
open scoped Pointwise ENNReal

namespace MathlibExt

section GeneralCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Set E}

/-- The unit vectors lying in `D`, as a subset of the unit sphere. -/
def sphereDirections (D : Set E) : Set (Metric.sphere (0 : E) 1) :=
  {u | (u : E) ∈ D}

/-- The **normalised solid angle** of `D`: the proportion `toSphere (sphereDirections D) /
toSphere univ` of the unit sphere occupied by the unit vectors in `D`, for Mathlib's sphere measure
`MeasureTheory.Measure.toSphere` of the volume. It is `0/0 = 0` in the zero space. -/
noncomputable def solidAngle (D : Set E) : ℝ :=
  (MeasureTheory.volume.toSphere (sphereDirections D)).toReal /
    (MeasureTheory.volume.toSphere (Set.univ : Set (Metric.sphere (0 : E) 1))).toReal

/-- The Gaussian mass `∫⁻ v in D, exp (-‖v‖²)` of a set `D`. -/
noncomputable def gaussianMass (D : Set E) : ℝ≥0∞ :=
  ∫⁻ v in D, ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))

/-- `D` is a **cone at the origin**: it is invariant under every positive dilation,
`t • v ∈ D ↔ v ∈ D` for all `t > 0`. -/
def IsConeAtOrigin (D : Set E) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ v : E, t • v ∈ D ↔ v ∈ D

private noncomputable def radialGaussianFactor : ℝ≥0∞ :=
  ∫⁻ r : Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(r : ℝ) ^ 2))
    ∂MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1)

private theorem integrable_exp_neg_norm_sq :
    MeasureTheory.Integrable (fun v : E => Real.exp (-‖v‖ ^ 2)) := by
  have complex_integrable := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (1 : ℂ)) (by simp) (0 : ℂ) (0 : E)
  apply complex_integrable.norm.congr
  filter_upwards with v
  simp only [Complex.norm_exp, zero_mul, add_zero, one_mul, neg_mul]
  rw [← Complex.ofReal_pow]
  simp only [Complex.neg_re, Complex.ofReal_re]

/-- The Gaussian mass of the whole space is positive and finite. -/
theorem gaussianMass_univ_pos_ne_top :
    0 < gaussianMass (Set.univ : Set E) ∧ gaussianMass (Set.univ : Set E) ≠ ⊤ := by
  have value : gaussianMass (Set.univ : Set E) =
      ENNReal.ofReal ((Real.pi : ℝ) ^ (Module.finrank ℝ E / 2 : ℝ)) := by
    unfold gaussianMass
    rw [MeasureTheory.setLIntegral_univ]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal integrable_exp_neg_norm_sq]
    · congr 1
      have integral_value := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E)
        (b := (1 : ℝ)) one_pos
      simpa only [neg_one_mul, div_one] using integral_value
    · filter_upwards with v
      exact Real.exp_nonneg _
  rw [value]
  constructor
  · apply ENNReal.ofReal_pos.mpr
    apply Real.rpow_pos_of_pos Real.pi_pos
  · exact ENNReal.ofReal_ne_top

private theorem toSphere_univ_pos_ne_top [Nontrivial E] :
    0 < MeasureTheory.volume.toSphere (Set.univ : Set (Metric.sphere (0 : E) 1)) ∧
      MeasureTheory.volume.toSphere (Set.univ : Set (Metric.sphere (0 : E) 1)) ≠ ⊤ :=
  ⟨pos_iff_ne_zero.mpr (MeasureTheory.Measure.measure_univ_ne_zero.mpr
    (MeasureTheory.Measure.toSphere_ne_zero _)), MeasureTheory.measure_ne_top _ _⟩

private theorem gaussianMass_eq (hD : MeasurableSet D) (hcone : IsConeAtOrigin D) [Nontrivial E] :
    gaussianMass D =
      MeasureTheory.volume.toSphere (sphereDirections D) * radialGaussianFactor (E := E) := by
  classical
  have dir_meas : MeasurableSet (sphereDirections D) :=
    hD.preimage continuous_subtype_val.measurable
  have exp_meas : Measurable (fun v : E => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_neg.comp (continuous_norm.pow 2))).measurable)
  have radial_eq : ∀ u : Metric.sphere (0 : E) 1,
      (∫⁻ r : Set.Ioi (0 : ℝ), (sphereDirections D ×ˢ Set.univ).indicator
          (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2))) (u, r)
          ∂MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1)) =
        (sphereDirections D).indicator (fun _ => radialGaussianFactor (E := E)) u := by
    intro u
    by_cases hu : u ∈ sphereDirections D
    · rw [Set.indicator_of_mem hu]
      apply MeasureTheory.lintegral_congr
      intro r
      rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hu, Set.mem_univ r⟩)]
    · rw [Set.indicator_of_notMem hu]
      rw [MeasureTheory.lintegral_congr_ae
        (Filter.Eventually.of_forall (fun r => by
          apply Set.indicator_of_notMem
          intro h
          exact hu h.1))]
      simp
  have prod_eq : (∫⁻ p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ),
        (sphereDirections D ×ˢ Set.univ).indicator
          (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2))) p
          ∂(MeasureTheory.volume.toSphere.prod
            (MeasureTheory.Measure.volumeIoiPow (Module.finrank ℝ E - 1)))) =
      MeasureTheory.volume.toSphere (sphereDirections D) * radialGaussianFactor (E := E) := by
    have F_meas : Measurable (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp
          ((measurable_snd.subtype_val.pow_const 2).neg))
    rw [MeasureTheory.lintegral_prod _
      (Measurable.indicator F_meas (dir_meas.prod MeasurableSet.univ)).aemeasurable]
    rw [MeasureTheory.lintegral_congr_ae
      (Filter.Eventually.of_forall (fun u => radial_eq u))]
    rw [MeasureTheory.lintegral_indicator dir_meas, MeasureTheory.setLIntegral_const]
    exact mul_comm _ _
  rw [← prod_eq]
  have transport := (MeasureTheory.volume.measurePreserving_homeomorphUnitSphereProd
    (E := E)).lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding
    ((sphereDirections D ×ˢ Set.univ).indicator
      (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
        ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2))))
  rw [← transport]
  have subtype_eq : (∫⁻ w : ({0}ᶜ : Set E),
        (sphereDirections D ×ˢ Set.univ).indicator
          (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2)))
          (homeomorphUnitSphereProd E w)
          ∂(MeasureTheory.volume.comap Subtype.val)) =
      gaussianMass D := by
    have point_eq : ∀ w : ({0}ᶜ : Set E),
        (sphereDirections D ×ˢ Set.univ).indicator
          (fun p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) =>
            ENNReal.ofReal (Real.exp (-(p.2 : ℝ) ^ 2)))
          (homeomorphUnitSphereProd E w) =
        D.indicator (fun v : E => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) w.val := by
      intro w
      have hw0 : w.val ≠ 0 := w.property
      have hnorm : 0 < ‖w.val‖ := norm_pos_iff.mpr hw0
      by_cases hDw : w.val ∈ D
      · have hdir : (homeomorphUnitSphereProd E w).1 ∈ sphereDirections D := by
          change ((homeomorphUnitSphereProd E w).1 : E) ∈ D
          rw [homeomorphUnitSphereProd_apply_fst_coe]
          exact (hcone ‖w.val‖⁻¹ (inv_pos.mpr hnorm) w.val).mpr hDw
        rw [Set.indicator_of_mem hDw]
        rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hdir, Set.mem_univ _⟩)]
        congr 1
        simp only [homeomorphUnitSphereProd_apply_snd_coe]
      · have hdir : (homeomorphUnitSphereProd E w).1 ∉ sphereDirections D := by
          intro hmem
          apply hDw
          have hmem' : ‖w.val‖⁻¹ • w.val ∈ D := by
            have hcoe : ((homeomorphUnitSphereProd E w).1 : E) ∈ D := hmem
            rwa [homeomorphUnitSphereProd_apply_fst_coe] at hcoe
          have hscaled : ‖w.val‖ • (‖w.val‖⁻¹ • w.val) ∈ D :=
            (hcone ‖w.val‖ hnorm (‖w.val‖⁻¹ • w.val)).mpr hmem'
          rwa [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul] at hscaled
        rw [Set.indicator_of_notMem hDw]
        rw [Set.indicator_of_notMem (fun h => hdir (Set.mem_prod.mp h).1)]
    rw [MeasureTheory.lintegral_congr point_eq]
    rw [MeasureTheory.lintegral_subtype_comap
      ((measurableSet_singleton (0 : E)).compl)
      (fun v : E => D.indicator (fun v : E => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) v)]
    rw [MeasureTheory.setLIntegral_indicator hD]
    have set_eq : D ∩ ({0}ᶜ : Set E) = D \ {0} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    rw [set_eq]
    unfold gaussianMass
    rw [MeasureTheory.Measure.restrict_congr_set
      (MeasureTheory.sdiff_null_ae_eq_self (MeasureTheory.measure_singleton (0 : E)))]
  exact subtype_eq.symm

/-- The solid angle of a measurable cone `D` in a nontrivial space is the ratio of the Gaussian
masses of `D` and of the whole space. -/
theorem solidAngle_eq_gaussian_ratio (hD : MeasurableSet D)
    (hcone : IsConeAtOrigin D) [Nontrivial E] :
    solidAngle D =
      (gaussianMass D).toReal / (gaussianMass (Set.univ : Set E)).toReal := by
  have htotal_cone : IsConeAtOrigin (Set.univ : Set E) := fun t _ v => by simp
  have eqD := gaussianMass_eq hD hcone
  have eqU := gaussianMass_eq MeasurableSet.univ htotal_cone
  have dir_univ : sphereDirections (Set.univ : Set E) =
      (Set.univ : Set (Metric.sphere (0 : E) 1)) := rfl
  rw [dir_univ] at eqU
  obtain ⟨hGpos, hGtop⟩ := gaussianMass_univ_pos_ne_top (E := E)
  obtain ⟨hSpos, hStop⟩ := toSphere_univ_pos_ne_top (E := E)
  have hRpos : 0 < radialGaussianFactor (E := E) := by
    by_contra hnot
    rw [not_lt, nonpos_iff_eq_zero] at hnot
    rw [eqU, hnot, mul_zero] at hGpos
    exact (lt_irrefl 0 hGpos).elim
  have hRtop : radialGaussianFactor (E := E) ≠ ⊤ := by
    intro hinf
    rw [eqU, hinf, ENNReal.mul_top hSpos.ne'] at hGtop
    exact hGtop rfl
  have hRne : (radialGaussianFactor (E := E)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hRpos.ne', hRtop⟩
  unfold solidAngle
  rw [eqD, eqU, ENNReal.toReal_mul, ENNReal.toReal_mul,
    mul_div_mul_right _ _ hRne]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sector_eq (hcone : IsConeAtOrigin D) :
    Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) ''
      sphereDirections D) = (D ∩ Metric.ball (0 : E) 1) \ {0} := by
  ext v
  constructor
  · rintro ⟨t, ht, y, hy, rfl⟩
    obtain ⟨u, huD, rfl⟩ := hy
    have hu1 : ‖(u : E)‖ = 1 := by
      have hprop := u.property
      rwa [Metric.mem_sphere, dist_zero_right] at hprop
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (hcone t ht.1 (u : E)).mpr huD
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1.le, hu1, mul_one]
      exact ht.2
    · simp only [Set.mem_singleton_iff]
      intro hzero
      have hnorm0 : ‖t • (u : E)‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le, hu1, mul_one] at hnorm0
      exact ht.1.ne' hnorm0
  · rintro ⟨⟨hvD, hvball⟩, hv0⟩
    have hv0' : v ≠ 0 := by simpa using hv0
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0'
    have hn1 : ‖v‖ < 1 := by
      rwa [Metric.mem_ball, dist_zero_right] at hvball
    have hsph : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have hdir : (⟨‖v‖⁻¹ • v, hsph⟩ : Metric.sphere (0 : E) 1) ∈ sphereDirections D :=
      (hcone ‖v‖⁻¹ (inv_pos.mpr hn) v).mpr hvD
    exact ⟨‖v‖, ⟨hn, hn1⟩, ‖v‖⁻¹ • v, ⟨⟨‖v‖⁻¹ • v, hsph⟩, hdir, rfl⟩,
      by change ‖v‖ • (‖v‖⁻¹ • v) = v
         rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]⟩

/-- **Solid angles are ratios of volumes.** For a measurable cone `D` in a nontrivial space and
every `r > 0`, `solidAngle D = volume (D ∩ ball 0 r) / volume (ball 0 r)`. -/
theorem solidAngle_eq_volume_ratio (hD : MeasurableSet D) (hcone : IsConeAtOrigin D)
    [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    solidAngle D =
      (MeasureTheory.volume (D ∩ Metric.ball (0 : E) r)).toReal /
        (MeasureTheory.volume (Metric.ball (0 : E) r)).toReal := by
  have dir_meas : MeasurableSet (sphereDirections D) :=
    hD.preimage continuous_subtype_val.measurable
  have sector_one : (MeasureTheory.volume (D ∩ Metric.ball (0 : E) 1)).toReal =
      (MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 •
        ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' sphereDirections D))).toReal := by
    rw [sector_eq hcone]
    rw [MeasureTheory.measure_sdiff_null (MeasureTheory.measure_singleton (0 : E))]
  have ball_one : (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal =
      (MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 •
        ((Subtype.val : Metric.sphere (0 : E) 1 → E) ''
          (Set.univ : Set (Metric.sphere (0 : E) 1))))).toReal := by
    have huniv : Set.Ioo (0 : ℝ) 1 •
        ((Subtype.val : Metric.sphere (0 : E) 1 → E) ''
          (Set.univ : Set (Metric.sphere (0 : E) 1))) =
        Metric.ball (0 : E) 1 \ {0} := by
      rw [Set.image_univ, Subtype.range_coe, Ioo_smul_sphere_zero (by norm_num) one_pos]
      simp
    rw [huniv, MeasureTheory.measure_sdiff_null (MeasureTheory.measure_singleton (0 : E))]
  have ratio_one : solidAngle D =
      (MeasureTheory.volume (D ∩ Metric.ball (0 : E) 1)).toReal /
        (MeasureTheory.volume (Metric.ball (0 : E) 1)).toReal := by
    unfold solidAngle
    rw [MeasureTheory.volume.toSphere_apply' dir_meas,
      MeasureTheory.volume.toSphere_apply' MeasurableSet.univ,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← sector_one, ← ball_one]
    rw [mul_div_mul_left _ _
      (show (ENNReal.toReal (Module.finrank ℝ E : ℝ≥0∞)) ≠ 0 by
        rw [ENNReal.toReal_natCast]
        exact_mod_cast Module.finrank_pos.ne')]
  have scaleD : D ∩ Metric.ball (0 : E) r = r • (D ∩ Metric.ball (0 : E) 1) := by
    ext v
    constructor
    · intro hv
      have hvnorm : ‖v‖ < r := by
        have hdist := Metric.mem_ball.mp hv.2
        rwa [dist_zero_right] at hdist
      refine ⟨r⁻¹ • v, ⟨(hcone r⁻¹ (inv_pos.mpr hr) v).mpr hv.1, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]
        rw [mul_comm]
        exact (div_lt_one hr).mpr hvnorm
      · change r • (r⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨w, hw, rfl⟩
      have hwnorm : ‖w‖ < 1 := by
        have hdist := Metric.mem_ball.mp hw.2
        rwa [dist_zero_right] at hdist
      refine ⟨(hcone r hr w).mpr hw.1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc r * ‖w‖ < r * 1 := mul_lt_mul_of_pos_left hwnorm hr
        _ = r := mul_one r
  have scaleBall : Metric.ball (0 : E) r = r • Metric.ball (0 : E) 1 := by
    ext v
    constructor
    · intro hv
      have hvnorm : ‖v‖ < r := by
        have hdist := Metric.mem_ball.mp hv
        rwa [dist_zero_right] at hdist
      refine ⟨r⁻¹ • v, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr)]
        rw [mul_comm]
        exact (div_lt_one hr).mpr hvnorm
      · change r • (r⁻¹ • v) = v
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · rintro ⟨w, hw, rfl⟩
      have hwnorm : ‖w‖ < 1 := by
        have hdist := Metric.mem_ball.mp hw
        rwa [dist_zero_right] at hdist
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc r * ‖w‖ < r * 1 := mul_lt_mul_of_pos_left hwnorm hr
        _ = r := mul_one r
  rw [ratio_one, scaleD, scaleBall,
    MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume hr.le,
    MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_mul, mul_div_mul_left]
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ r ^ Module.finrank ℝ E)]
  exact (pow_pos hr _).ne'

/-- The solid angle of any set lies in `[0, 1]`. -/
theorem solidAngle_nonneg_le_one (D : Set E) : 0 ≤ solidAngle D ∧ solidAngle D ≤ 1 := by
  unfold solidAngle
  exact ⟨by positivity, div_le_one_of_le₀ (ENNReal.toReal_mono
    (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono (Set.subset_univ _)))
    ENNReal.toReal_nonneg⟩

end GeneralCone

section ProductCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : Submodule ℝ E} {W : Set Kᗮ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem preimage_orthogonalProjectionOnto_eq [K.HasOrthogonalProjection] :
    Kᗮ.orthogonalProjectionOnto ⁻¹' W =
      {v : E | (WithLp.ofLp (K.orthogonalDecomposition v)).2 ∈ W} := by
  ext v
  simp [Submodule.orthogonalDecomposition_apply]

/-- For a submodule `K` and a measurable `W ⊆ Kᗮ`, the Gaussian mass of the set of vectors whose
orthogonal projection to `Kᗮ` lies in `W` is the Gaussian mass of `K` times that of `W`. -/
theorem gaussianMass_productCone (hW : MeasurableSet W) :
    gaussianMass (Kᗮ.orthogonalProjectionOnto ⁻¹' W) =
      gaussianMass (Set.univ : Set K) * gaussianMass W := by
  classical
  rw [preimage_orthogonalProjectionOnto_eq]
  set e := K.orthogonalDecomposition with e_def
  have gauss_meas : Measurable (fun v : E => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp (continuous_neg.comp (continuous_norm.pow 2))).measurable)
  have step1 : gaussianMass {v : E | (WithLp.ofLp (e v)).2 ∈ W} =
      ∫⁻ q : WithLp 2 (K × Kᗮ), (Set.univ ×ˢ W).indicator
          (fun p : K × Kᗮ => ENNReal.ofReal
            (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) (WithLp.ofLp q) := by
    rw [show gaussianMass {v : E | (WithLp.ofLp (e v)).2 ∈ W} =
        ∫⁻ v : E, ({v : E | (WithLp.ofLp (e v)).2 ∈ W}).indicator
          (fun v : E => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) v from
      (MeasureTheory.lintegral_indicator
        (by measurability : MeasurableSet {v : E | (WithLp.ofLp (e v)).2 ∈ W}) _).symm]
    rw [← e.measurePreserving.lintegral_comp_emb e.toHomeomorph.measurableEmbedding]
    apply MeasureTheory.lintegral_congr
    intro v
    by_cases hv : (WithLp.ofLp (e v)).2 ∈ W
    · rw [Set.indicator_of_mem (show v ∈ {v : E | (WithLp.ofLp (e v)).2 ∈ W} from hv)]
      rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ _, hv⟩)]
      congr 1
      have hdecomp : WithLp.ofLp (e v) =
          (K.orthogonalProjectionOnto v, Kᗮ.orthogonalProjectionOnto v) := by
        change WithLp.ofLp (K.orthogonalDecomposition v) = _
        rw [Submodule.orthogonalDecomposition_apply, WithLp.ofLp_toLp]
      have hnormsq : ‖v‖ ^ 2 = ‖K.orthogonalProjectionOnto v‖ ^ 2 +
          ‖Kᗮ.orthogonalProjectionOnto v‖ ^ 2 :=
        K.norm_sq_eq_add_norm_sq_projection v
      rw [hdecomp, hnormsq]
    · rw [Set.indicator_of_notMem (show v ∉ {v : E | (WithLp.ofLp (e v)).2 ∈ W} from hv)]
      rw [Set.indicator_of_notMem (fun h => hv (Set.mem_prod.mp h).2)]
  rw [step1]
  have step2 : (∫⁻ q : WithLp 2 (K × Kᗮ), (Set.univ ×ˢ W).indicator
        (fun p : K × Kᗮ => ENNReal.ofReal
          (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) (WithLp.ofLp q)) =
      ∫⁻ p : K × Kᗮ, (Set.univ ×ˢ W).indicator
          (fun p : K × Kᗮ => ENNReal.ofReal
            (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) p := by
    exact (WithLp.volume_preserving_ofLp (U := K) (V := Kᗮ)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (K × Kᗮ)).symm.measurableEmbedding _
  rw [step2]
  have step3 : (∫⁻ p : K × Kᗮ, (Set.univ ×ˢ W).indicator
        (fun p : K × Kᗮ => ENNReal.ofReal
          (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) p) =
      (∫⁻ a : K, ENNReal.ofReal (Real.exp (-‖a‖ ^ 2))) *
        ∫⁻ w : Kᗮ, W.indicator (fun w : Kᗮ => ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) w := by
    have hpoint : ∀ p : K × Kᗮ, (Set.univ ×ˢ W).indicator
          (fun p : K × Kᗮ => ENNReal.ofReal
            (Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)))) p =
        (fun a : K => ENNReal.ofReal (Real.exp (-‖a‖ ^ 2))) p.1 *
          W.indicator (fun w : Kᗮ => ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) p.2 := by
      intro p
      by_cases hw : p.2 ∈ W
      · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ _, hw⟩),
          Set.indicator_of_mem hw]
        rw [show (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) = (-‖p.1‖ ^ 2) + (-‖p.2‖ ^ 2) by ring,
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      · rw [Set.indicator_of_notMem (fun h => hw (Set.mem_prod.mp h).2),
          Set.indicator_of_notMem hw, mul_zero]
    rw [MeasureTheory.lintegral_congr hpoint]
    exact MeasureTheory.lintegral_prod_mul (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (show Measurable (fun a : K => ENNReal.ofReal (Real.exp (-‖a‖ ^ 2))) from
        ENNReal.measurable_ofReal.comp
          ((Real.continuous_exp.comp
            (continuous_neg.comp (continuous_norm.pow 2))).measurable)).aemeasurable
      (Measurable.indicator
        (show Measurable (fun w : Kᗮ => ENNReal.ofReal (Real.exp (-‖w‖ ^ 2))) from
          ENNReal.measurable_ofReal.comp
            ((Real.continuous_exp.comp
              (continuous_neg.comp (continuous_norm.pow 2))).measurable)) hW).aemeasurable
  rw [step3]
  unfold gaussianMass
  rw [MeasureTheory.setLIntegral_univ, ← MeasureTheory.lintegral_indicator hW]

end ProductCone

/-- A linear isometric equivalence `E ≃ₗᵢ[ℝ] F` between finite-dimensional real inner product spaces
preserves the Gaussian mass of every measurable set. -/
theorem gaussianMass_image_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : E ≃ₗᵢ[ℝ] F) {S : Set E} (hS : MeasurableSet S) :
    gaussianMass (f '' S) = gaussianMass S := by
  classical
  have image_meas : MeasurableSet (f '' S) :=
    f.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS
  have whole_image : gaussianMass (f '' S) =
      ∫⁻ y, (f '' S).indicator (fun v : F => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) y := by
    unfold gaussianMass
    exact (MeasureTheory.lintegral_indicator image_meas _).symm
  have whole_source : gaussianMass S =
      ∫⁻ x, S.indicator (fun v : E => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) x := by
    unfold gaussianMass
    exact (MeasureTheory.lintegral_indicator hS _).symm
  rw [whole_image, whole_source,
    ← f.measurePreserving.lintegral_comp_emb f.toHomeomorph.measurableEmbedding]
  apply MeasureTheory.lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem f hx), Set.indicator_of_mem hx]
    rw [f.norm_map]
  · rw [Set.indicator_of_notMem hx]
    apply Set.indicator_of_notMem
    rintro ⟨y, hy, hyx⟩
    exact hx (f.injective hyx ▸ hy)


section ProductCancellation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {K : Submodule ℝ E} {W : Set Kᗮ}

/-- **Solid angle of a product cone.** For a submodule `K` of `E` and a measurable cone `W` in
the (nontrivial) orthogonal complement `Kᗮ`, the set `Kᗮ.orthogonalProjectionOnto ⁻¹' W` of vectors
of `E` whose orthogonal projection to `Kᗮ` lies in `W` has the same solid angle in `E` as `W` has in
`Kᗮ`. -/
theorem solidAngle_productCone (hW : MeasurableSet W) (hWcone : IsConeAtOrigin W)
    [Nontrivial Kᗮ] :
    solidAngle (Kᗮ.orthogonalProjectionOnto ⁻¹' W) = solidAngle W := by
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := exists_ne (0 : Kᗮ)
    exact nontrivial_of_ne (w : E) 0 (by simpa using hw)
  have hprod_meas : MeasurableSet (Kᗮ.orthogonalProjectionOnto ⁻¹' W) :=
    hW.preimage (Kᗮ.orthogonalProjectionOnto.continuous.measurable)
  have hprod_cone : IsConeAtOrigin (Kᗮ.orthogonalProjectionOnto ⁻¹' W) := by
    intro t ht v
    simp only [Set.mem_preimage, map_smul]
    exact hWcone t ht _
  rw [solidAngle_eq_gaussian_ratio hprod_meas hprod_cone,
    solidAngle_eq_gaussian_ratio hW hWcone, gaussianMass_productCone hW]
  have huniv : gaussianMass (Set.univ : Set E) =
      gaussianMass (Set.univ : Set K) * gaussianMass (Set.univ : Set Kᗮ) := by
    have h := gaussianMass_productCone (K := K) (W := Set.univ) MeasurableSet.univ
    rwa [Set.preimage_univ] at h
  rw [huniv, ENNReal.toReal_mul, ENNReal.toReal_mul]
  obtain ⟨hKpos, hKtop⟩ := gaussianMass_univ_pos_ne_top (E := K)
  have hKne : (gaussianMass (Set.univ : Set K)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hKpos.ne', hKtop⟩
  rw [mul_div_mul_left _ _ hKne]

end ProductCancellation

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The whole space has solid angle `1` (in a nontrivial space). -/
theorem solidAngle_univ [Nontrivial E] : solidAngle (Set.univ : Set E) = 1 := by
  obtain ⟨hSpos, hStop⟩ := toSphere_univ_pos_ne_top (E := E)
  exact div_self (ENNReal.toReal_pos hSpos.ne' hStop).ne'

/-- The empty set has solid angle `0`. -/
theorem solidAngle_empty : solidAngle (∅ : Set E) = 0 := by
  have h : sphereDirections (∅ : Set E) = ∅ := rfl
  simp [solidAngle, h]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The image of a cone at the origin under a linear isometric equivalence of `E` is a cone at the
origin. -/
theorem IsConeAtOrigin.image_linearIsometryEquiv {D : Set E} (hD : IsConeAtOrigin D)
    (f : E ≃ₗᵢ[ℝ] E) : IsConeAtOrigin (f '' D) := by
  intro t ht v
  constructor
  · rintro ⟨w, hw, hwv⟩
    refine ⟨t⁻¹ • w, (hD t⁻¹ (inv_pos.mpr ht) w).mpr hw, ?_⟩
    rw [map_smul, hwv, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  · rintro ⟨w, hw, rfl⟩
    exact ⟨t • w, (hD t ht w).mpr hw, map_smul f t w⟩

/-- **Solid angles are invariant under linear isometric equivalences.** For a measurable cone `D` at
the origin in a nontrivial space and a linear isometric equivalence `f` of `E`,
`solidAngle (f '' D) = solidAngle D`. -/
theorem solidAngle_image_linearIsometryEquiv [Nontrivial E] {D : Set E} (hD : MeasurableSet D)
    (hcone : IsConeAtOrigin D) (f : E ≃ₗᵢ[ℝ] E) : solidAngle (f '' D) = solidAngle D := by
  have himage : MeasurableSet (f '' D) :=
    f.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hD
  rw [solidAngle_eq_gaussian_ratio himage (hcone.image_linearIsometryEquiv f),
    solidAngle_eq_gaussian_ratio hD hcone, gaussianMass_image_linearIsometryEquiv f hD]

end Basic

end MathlibExt
