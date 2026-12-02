/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.Lebesgue.SolidAngle
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Solid angles of wedges

The wedge spanned by two vectors `u, v` of a real inner product space is Mathlib's cone hull
`PointedCone.hull ℝ {u, v}`, the set of vectors `a • u + b • v` with `a, b ≥ 0`
(`mem_hull_pair_iff`); like every pointed cone it is a cone at the origin
(`isConeAtOrigin_pointedCone`), and it is measurable (`measurableSet_hull_pair`). We prove that in
a two-dimensional inner product space the wedge spanned by nonzero vectors `u, v` with
`0 < angle u v < π` has normalised solid angle `angle u v / (2 * π)` (`solidAngle_hull_pair`),
where `angle` is Mathlib's unoriented angle `InnerProductGeometry.angle`. Consequently, for a
submodule `K` of a finite-dimensional space whose orthogonal complement is two-dimensional, and
for such nonzero `u, v` in `Kᗮ` with `0 < angle u v < π`, the dihedral wedge of vectors whose
orthogonal projection to `Kᗮ` lies in the wedge of `u, v` has solid angle `angle u v / (2 * π)`
(`solidAngle_preimage_hull_pair`).

For the planar computation we first replace `u, v` by the unit directions `u / ‖u‖, v / ‖v‖`,
which span the same wedge and make the same angle, and choose the orientation in which the area
form of these two unit vectors is `sin (angle u v)` (for non-unit vectors the area form also
carries the factor `‖u‖ ‖v‖`), and orthonormal coordinates with first axis `u / ‖u‖`. In these
coordinates the wedge is the cone hull of `(1, 0)` and `(cos θ, sin θ)`, `θ = angle u v`, which
differs from the polar sector of angles `(0, θ)` by its two boundary rays, a null set; polar
coordinates give its Gaussian mass as `θ` times a radial factor, against `2 * π` times that factor
for the whole plane.

## Main declarations

* `MathlibExt.mem_hull_pair_iff`, `MathlibExt.coe_hull_pair`,
  `MathlibExt.isConeAtOrigin_pointedCone`, `MathlibExt.measurableSet_hull_pair`.
* `MathlibExt.solidAngle_hull_pair`, `MathlibExt.solidAngle_preimage_hull_pair`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  §11.1 (solid angles of dihedral wedges).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Topology Metric Filter
open scoped Pointwise ENNReal

namespace MathlibExt

section PolarSector

private noncomputable def coordGaussian (p : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)))

private noncomputable def radialPolarFactor : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-r ^ 2))

private theorem radialPolarFactor_pos_ne_top :
    0 < radialPolarFactor ∧ radialPolarFactor ≠ ⊤ := by
  constructor
  · have hlower : ENNReal.ofReal (Real.exp (-4)) * 1 ≤ radialPolarFactor := by
      unfold radialPolarFactor
      have step_a : ENNReal.ofReal (Real.exp (-4)) * 1 =
          ∫⁻ _r in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := by
        rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
        norm_num [mul_comm]
      have step_b : (∫⁻ _r in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4))) ≤
          ∫⁻ r in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (r * Real.exp (-r ^ 2)) := by
        apply MeasureTheory.lintegral_mono_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
        apply ENNReal.ofReal_le_ofReal
        have hr1 : (1 : ℝ) ≤ r := hr.1.le
        have hr2 : r ≤ 2 := hr.2
        have hexp : Real.exp (-4) ≤ Real.exp (-r ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc Real.exp (-4) = 1 * Real.exp (-4) := (one_mul _).symm
          _ ≤ r * Real.exp (-r ^ 2) :=
            mul_le_mul hr1 hexp (Real.exp_nonneg _) (by linarith)
      have step_c : (∫⁻ r in Set.Ioc (1 : ℝ) 2, ENNReal.ofReal (r * Real.exp (-r ^ 2))) ≤
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-r ^ 2)) :=
        MeasureTheory.lintegral_mono_set (fun r hr => by
          have hr1 : (1 : ℝ) < r := hr.1
          exact Set.mem_Ioi.mpr (by linarith))
      exact step_a.le.trans (step_b.trans step_c)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-4)) * 1 := by positivity
    exact lt_of_lt_of_le hpos hlower
  · have hint : MeasureTheory.IntegrableOn (fun r : ℝ => r * Real.exp (-r ^ 2))
        (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
        (s := (1 : ℝ)) (by norm_num)
      refine h.congr_fun (fun r _hr => ?_) measurableSet_Ioi
      simp only [Real.rpow_one, neg_one_mul]
    have hfin := hint.setLIntegral_lt_top (μ := MeasureTheory.volume)
    exact ne_top_of_lt hfin

private theorem integral_rect_gaussian {a b : ℝ} :
    (∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo a b,
      ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2))) =
      radialPolarFactor * ENNReal.ofReal (b - a) := by
  classical
  set rect : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo a b with rect_def
  have rect_meas : MeasurableSet rect := measurableSet_Ioi.prod measurableSet_Ioo
  have F_meas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_fst.mul
        (Real.measurable_exp.comp ((measurable_fst.pow_const 2).neg)))
  rw [← MeasureTheory.lintegral_indicator rect_meas]
  change (∫⁻ a : ℝ × ℝ, rect.indicator
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2))) a
      ∂(MeasureTheory.volume.prod MeasureTheory.volume)) = _
  rw [MeasureTheory.lintegral_prod _
    (Measurable.indicator F_meas rect_meas).aemeasurable]
  have hinner : ∀ r : ℝ, (∫⁻ φ : ℝ, rect.indicator
        (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2))) (r, φ)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun r : ℝ => ENNReal.ofReal (b - a) * ENNReal.ofReal (r * Real.exp (-r ^ 2))) r := by
    intro r
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hr]
      have hset : (∫⁻ φ : ℝ, rect.indicator
            (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2))) (r, φ)) =
          ∫⁻ _φ in Set.Ioo a b, ENNReal.ofReal (r * Real.exp (-r ^ 2)) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        apply MeasureTheory.lintegral_congr
        intro φ
        by_cases hφ : φ ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hr, hφ⟩), Set.indicator_of_mem hφ]
        · rw [Set.indicator_of_notMem (fun h => hφ (Set.mem_prod.mp h).2),
            Set.indicator_of_notMem hφ]
      rw [hset, MeasureTheory.setLIntegral_const, Real.volume_Ioo]
      exact mul_comm _ _
    · rw [Set.indicator_of_notMem hr]
      rw [MeasureTheory.lintegral_congr_ae
        (Filter.Eventually.of_forall (fun φ => by
          apply Set.indicator_of_notMem
          intro h
          exact hr h.1))]
      simp
  rw [MeasureTheory.lintegral_congr hinner]
  rw [MeasureTheory.lintegral_indicator measurableSet_Ioi]
  unfold radialPolarFactor
  rw [MeasureTheory.lintegral_const_mul (ENNReal.ofReal (b - a))
    (f := fun r : ℝ => ENNReal.ofReal (r * Real.exp (-r ^ 2)))
    (ENNReal.measurable_ofReal.comp
      (measurable_id.mul
        (Real.measurable_exp.comp ((measurable_id.pow_const 2).neg))))]
  exact mul_comm _ _

private theorem coordGaussian_total :
    (∫⁻ p : ℝ × ℝ, coordGaussian p) =
      radialPolarFactor * ENNReal.ofReal (2 * Real.pi) := by
  have hpolar := lintegral_comp_polarCoord_symm coordGaussian
  rw [← hpolar]
  have hpoint : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • coordGaussian (polarCoord.symm p) =
        ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2)) := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    unfold coordGaussian
    rw [polarCoord_symm_apply]
    dsimp only [Prod.fst, Prod.snd]
    rw [ENNReal.ofReal_mul hp1.le]
    congr 1
    congr 1
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have hcs : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
          p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [hcs, mul_one]
    rw [htrig]
  rw [MeasureTheory.setLIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl]
  rw [integral_rect_gaussian]
  congr 1
  congr 1
  ring

private theorem coordGaussian_polarSector {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (∫⁻ p in polarCoord.symm '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 θ), coordGaussian p) =
      radialPolarFactor * ENNReal.ofReal θ := by
  classical
  set rect : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 θ with rect_def
  set sector : Set (ℝ × ℝ) := polarCoord.symm '' rect with sector_def
  have rect_sub_target : rect ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1, ⟨by linarith [hp.2.1], lt_trans hp.2.2 hθπ⟩⟩
  have sector_meas : MeasurableSet sector :=
    (polarCoord.symm.isOpen_image_of_subset_source
      (s := rect) (by rw [rect_def]; exact isOpen_Ioi.prod isOpen_Ioo)
      rect_sub_target).measurableSet
  have hpolar := lintegral_comp_polarCoord_symm (sector.indicator coordGaussian)
  have hind : (∫⁻ p : ℝ × ℝ, sector.indicator coordGaussian p) =
      ∫⁻ p in sector, coordGaussian p :=
    MeasureTheory.lintegral_indicator sector_meas coordGaussian
  rw [← hind, ← hpolar]
  have hpoint : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • sector.indicator coordGaussian (polarCoord.symm p) =
        rect.indicator (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 * Real.exp (-q.1 ^ 2))) p := by
    intro p hp
    by_cases hrect : p ∈ rect
    · have hsec : polarCoord.symm p ∈ sector :=
        ⟨p, hrect, rfl⟩
      rw [Set.indicator_of_mem hsec, Set.indicator_of_mem hrect]
      have hp1 : 0 < p.1 := hp.1
      unfold coordGaussian
      rw [polarCoord_symm_apply]
      dsimp only [Prod.fst, Prod.snd]
      rw [ENNReal.ofReal_mul hp1.le]
      congr 1
      congr 1
      have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        have hcs : Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq p.2
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
            p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [hcs, mul_one]
      rw [htrig]
    · have hsec : polarCoord.symm p ∉ sector := by
        intro hmem
        obtain ⟨q, hq, hqq⟩ := hmem
        apply hrect
        have hinj : q = p :=
          polarCoord.symm.injOn (rect_sub_target hq) hp hqq
        rwa [← hinj]
      rw [Set.indicator_of_notMem hsec, Set.indicator_of_notMem hrect, smul_zero]
  rw [MeasureTheory.setLIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  have rect_meas : MeasurableSet rect := measurableSet_Ioi.prod measurableSet_Ioo
  have htarget : (∫⁻ p in polarCoord.target,
      rect.indicator (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 * Real.exp (-q.1 ^ 2))) p) =
      ∫⁻ p in rect, (fun q : ℝ × ℝ => ENNReal.ofReal (q.1 * Real.exp (-q.1 ^ 2))) p := by
    rw [MeasureTheory.setLIntegral_indicator rect_meas]
    rw [Set.inter_eq_left.mpr rect_sub_target]
  rw [htarget, rect_def, integral_rect_gaussian]
  simp

end PolarSector

section HullPair

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The cone hull of `{u, v}` (Mathlib's `PointedCone.hull ℝ {u, v}`) consists of the vectors
`a • u + b • v` with `a, b ≥ 0`. -/
theorem mem_hull_pair_iff {u v w : E} :
    w ∈ PointedCone.hull ℝ {u, v} ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • u + b • v := by
  rw [PointedCone.hull, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, b, a.2, b.2, rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

/-- The cone hull of `{u, v}`, as a set, is `{a • u + b • v | a, b ≥ 0}`. -/
theorem coe_hull_pair (u v : E) :
    ((PointedCone.hull ℝ {u, v} : PointedCone ℝ E) : Set E) =
      {w | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • u + b • v} := by
  ext w
  exact mem_hull_pair_iff

end Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A pointed cone is a cone at the origin. -/
theorem isConeAtOrigin_pointedCone (C : PointedCone ℝ E) : IsConeAtOrigin (C : Set E) := by
  intro t ht v
  constructor
  · intro h
    have h' := C.smul_mem (inv_pos.mpr ht).le h
    rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at h'
  · intro h
    exact C.smul_mem ht.le h

private theorem coe_hull_pair_eq_image (u v : E) :
    ((PointedCone.hull ℝ {u, v} : PointedCone ℝ E) : Set E) =
      (fun p : ℝ × ℝ => p.1 ^ 2 • u + p.2 ^ 2 • v) '' Set.univ := by
  rw [coe_hull_pair]
  ext w
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨(√a, √b), trivial, by simp [Real.sq_sqrt ha, Real.sq_sqrt hb]⟩
  · rintro ⟨p, -, rfl⟩
    exact ⟨p.1 ^ 2, p.2 ^ 2, sq_nonneg _, sq_nonneg _, rfl⟩

/-- The cone hull of two vectors is Borel measurable (it is σ-compact). -/
theorem measurableSet_hull_pair [MeasurableSpace E] [BorelSpace E] (u v : E) :
    MeasurableSet ((PointedCone.hull ℝ {u, v} : PointedCone ℝ E) : Set E) := by
  have hs : IsSigmaCompact ((PointedCone.hull ℝ {u, v} : PointedCone ℝ E) : Set E) := by
    rw [coe_hull_pair_eq_image]
    exact isSigmaCompact_univ.image (by fun_prop)
  obtain ⟨K, hK, hKs⟩ := hs
  rw [← hKs]
  exact MeasurableSet.iUnion fun n => (hK n).measurableSet

private theorem hull_pair_smul_smul (u v : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    PointedCone.hull ℝ {r • u, s • v} = PointedCone.hull ℝ {u, v} := by
  apply SetLike.coe_injective
  rw [coe_hull_pair, coe_hull_pair]
  ext w
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨a * r, b * s, by positivity, by positivity, by rw [mul_smul, mul_smul]⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a * r⁻¹, b * s⁻¹, by positivity, by positivity, ?_⟩
    rw [smul_smul, smul_smul, mul_assoc, mul_assoc, inv_mul_cancel₀ hr.ne',
      inv_mul_cancel₀ hs.ne', mul_one, mul_one]

end HullPair

/-- The cone hull of `(1, 0)` and `(cos θ, sin θ)` in `ℝ × ℝ`. -/
private noncomputable def coneSet (θ : ℝ) : Set (ℝ × ℝ) :=
  ((PointedCone.hull ℝ {((1 : ℝ), (0 : ℝ)), (Real.cos θ, Real.sin θ)} :
    PointedCone ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))

private theorem mem_coneSet_iff {θ : ℝ} {p : ℝ × ℝ} :
    p ∈ coneSet θ ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ p = (a + b * Real.cos θ, b * Real.sin θ) := by
  rw [coneSet, SetLike.mem_coe, mem_hull_pair_iff]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add]

section AdaptedCoordinates
variable {Plane : Type*} [NormedAddCommGroup Plane] [InnerProductSpace ℝ Plane]
    [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane]
    [Fact (Module.finrank ℝ Plane = 2)]

private noncomputable def coordOfBasis (b : OrthonormalBasis (Fin 2) ℝ Plane) (x : Plane) : ℝ × ℝ :=
  (b.repr x 0, b.repr x 1)

omit [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane] in
private theorem orthonormal_turn_rotate (o : Orientation ℝ Plane (Fin 2)) {u : Plane}
    (hu : ‖u‖ = 1) :
    Orthonormal ℝ ![u, o.rightAngleRotation u] := by
  have hJ : ‖o.rightAngleRotation u‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact hu
  have horth : inner ℝ u (o.rightAngleRotation u) = 0 := by
    have h := o.inner_rightAngleRotation_self u
    rwa [real_inner_comm] at h
  constructor
  · intro i; fin_cases i <;> simp [hu, hJ]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]

private noncomputable def adaptedBasis (o : Orientation ℝ Plane (Fin 2)) {u : Plane}
    (hu : ‖u‖ = 1) :
    OrthonormalBasis (Fin 2) ℝ Plane :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_turn_rotate o hu)
    (by
      rw [Fintype.card_fin]
      exact (Fact.out : Module.finrank ℝ Plane = 2).symm)).toOrthonormalBasis
      (by simpa using orthonormal_turn_rotate o hu)

omit [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane] in
private theorem adaptedBasis_apply_zero (o : Orientation ℝ Plane (Fin 2)) {u : Plane}
    (hu : ‖u‖ = 1) :
    adaptedBasis o hu 0 = u := by simp [adaptedBasis]

omit [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane] in
private theorem adaptedBasis_apply_one (o : Orientation ℝ Plane (Fin 2)) {u : Plane}
    (hu : ‖u‖ = 1) :
    adaptedBasis o hu 1 = o.rightAngleRotation u := by simp [adaptedBasis]

omit [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane] in
private theorem coord_adapted (o : Orientation ℝ Plane (Fin 2)) {u v : Plane}
    (hu : ‖u‖ = 1) {θ : ℝ}
    (hinner : inner ℝ u v = Real.cos θ)
    (harea : o.areaForm u v = Real.sin θ) :
    coordOfBasis (adaptedBasis o hu) v = (Real.cos θ, Real.sin θ) := by
  have hc0 : (adaptedBasis o hu).repr v 0 = Real.cos θ := by
    have h := OrthonormalBasis.repr_apply_apply (adaptedBasis o hu) v (0 : Fin 2)
    rw [adaptedBasis_apply_zero] at h
    rw [← hinner]
    exact h
  have hc1 : (adaptedBasis o hu).repr v 1 = Real.sin θ := by
    have h := OrthonormalBasis.repr_apply_apply (adaptedBasis o hu) v (1 : Fin 2)
    rw [adaptedBasis_apply_one] at h
    rw [← harea, ← o.inner_rightAngleRotation_left]
    exact h
  ext <;> simp [coordOfBasis, hc0, hc1]

omit [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane] in
/-- In the adapted coordinates of `u`, the cone hull of `u, v` is the cone hull of `(1, 0)` and
`(cos θ, sin θ)`. -/
private theorem coord_image_hull_pair (o : Orientation ℝ Plane (Fin 2)) {u v : Plane}
    (hu : ‖u‖ = 1) {θ : ℝ}
    (hinner : inner ℝ u v = Real.cos θ)
    (harea : o.areaForm u v = Real.sin θ) :
    coordOfBasis (adaptedBasis o hu) '' ((PointedCone.hull ℝ {u, v} : PointedCone ℝ Plane) :
      Set Plane) = coneSet θ := by
  rw [coe_hull_pair]
  have hcoord_u : coordOfBasis (adaptedBasis o hu) u = (1, 0) := by
    have hc0 : (adaptedBasis o hu).repr u 0 = 1 := by
      have h := OrthonormalBasis.repr_apply_apply (adaptedBasis o hu) u (0 : Fin 2)
      rw [adaptedBasis_apply_zero, real_inner_self_eq_norm_sq, hu] at h
      simpa using h
    have hc1 : (adaptedBasis o hu).repr u 1 = 0 := by
      have h := OrthonormalBasis.repr_apply_apply (adaptedBasis o hu) u (1 : Fin 2)
      rw [adaptedBasis_apply_one] at h
      have horth : inner ℝ (o.rightAngleRotation u) u = 0 := o.inner_rightAngleRotation_self u
      rw [← horth]
      exact h
    ext <;> simp [coordOfBasis, hc0, hc1]
  have hcoord_v := coord_adapted o hu hinner harea
  ext p
  rw [mem_coneSet_iff]
  constructor
  · rintro ⟨w, ⟨a, b, ha, hb, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, ?_⟩
    have hlin : coordOfBasis (adaptedBasis o hu) (a • u + b • v) =
        a • coordOfBasis (adaptedBasis o hu) u + b • coordOfBasis (adaptedBasis o hu) v := by
      ext <;> simp [coordOfBasis, map_add, map_smul]
    rw [hlin, hcoord_u, hcoord_v]
    ext <;> simp
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a • u + b • v, ⟨a, b, ha, hb, rfl⟩, ?_⟩
    have hlin : coordOfBasis (adaptedBasis o hu) (a • u + b • v) =
        a • coordOfBasis (adaptedBasis o hu) u + b • coordOfBasis (adaptedBasis o hu) v := by
      ext <;> simp [coordOfBasis, map_add, map_smul]
    rw [hlin, hcoord_u, hcoord_v]
    ext <;> simp


end AdaptedCoordinates

section SectorAE

private theorem line_volume_zero (d : ℝ × ℝ) (hd : d ≠ 0) :
    MeasureTheory.volume (Set.range (fun t : ℝ => t • d)) = 0 := by
  have hspan : (Submodule.span ℝ {d} : Submodule ℝ (ℝ × ℝ)) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (Submodule.span ℝ {d} : Submodule ℝ (ℝ × ℝ)) = 1 :=
      finrank_span_singleton hd
    have h2 : Module.finrank ℝ (Submodule.span ℝ {d} : Submodule ℝ (ℝ × ℝ)) = 2 := by
      rw [htop, finrank_top]
      simp [Module.finrank_prod]
    omega
  have hzero := MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume
    (Submodule.span ℝ {d} : Submodule ℝ (ℝ × ℝ)) hspan
  have hrange : Set.range (fun t : ℝ => t • d) =
      ((Submodule.span ℝ {d} : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    ext p
    constructor
    · rintro ⟨t, rfl⟩
      exact (Submodule.span ℝ {d}).smul_mem t (Submodule.subset_span (Set.mem_singleton _))
    · intro hp
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hp
      exact ⟨t, ht⟩
  exact hrange ▸ hzero

private theorem sector_subset_coneSet {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    polarCoord.symm '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 θ) ⊆ coneSet θ := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  rintro p ⟨⟨r, φ⟩, ⟨hr, hφ⟩, rfl⟩
  rw [mem_coneSet_iff, polarCoord_symm_apply]
  have hdiff_nonneg : 0 ≤ θ - φ := by linarith [hφ.2]
  have hdiff_le_pi : θ - φ ≤ Real.pi := by linarith [hφ.1, hθπ, Real.pi_pos]
  have hφ_le_pi : φ ≤ Real.pi := by linarith [hφ.2, hθπ]
  refine ⟨r * Real.sin (θ - φ) / Real.sin θ, r * Real.sin φ / Real.sin θ,
    div_nonneg (mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi
      hdiff_nonneg hdiff_le_pi)) hsin.le,
    div_nonneg (mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1.le
      hφ_le_pi)) hsin.le, ?_⟩
  ext
  · dsimp only
    field_simp
    rw [Real.sin_sub]
    ring
  · dsimp only
    field_simp

private theorem coneSet_diff_sector_subset {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    coneSet θ \ (polarCoord.symm '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 θ)) ⊆
      Set.range (fun t : ℝ => t • (1, 0)) ∪
        Set.range (fun t : ℝ => t • (Real.cos θ, Real.sin θ)) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  intro p hp
  obtain ⟨hp1, hnot⟩ := hp
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_coneSet_iff.mp hp1
  by_cases ha0 : a = 0
  · right
    refine ⟨b, ?_⟩
    rw [ha0]
    ext <;> simp
  · by_cases hb0 : b = 0
    · left
      refine ⟨a, ?_⟩
      rw [hb0]
      ext <;> simp
    · exfalso
      apply hnot
      have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      set z : ℂ := Complex.equivRealProd.symm (a + b * Real.cos θ, b * Real.sin θ) with z_def
      have hp2 : (0:ℝ) < b * Real.sin θ := mul_pos hb_pos hsin
      have hz : z ≠ 0 := by
        intro hz0
        have him : z.im = 0 := by rw [hz0]; simp
        have : z.im = b * Real.sin θ := rfl
        rw [this] at him
        linarith
      have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have harg_mem : Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
      have hsin_arg : Real.sin (Complex.arg z) = b * Real.sin θ / ‖z‖ := by
        rw [Complex.sin_arg]
        congr 1
      have hsin_arg_pos : 0 < Real.sin (Complex.arg z) := by
        rw [hsin_arg]
        exact div_pos hp2 hnorm
      have harg_pos : 0 < Complex.arg z := by
        by_contra hle
        push Not at hle
        have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle harg_mem.1.le
        linarith
      have hsin_sub : Real.sin (θ - Complex.arg z) =
          a * Real.sin θ / ‖z‖ := by
        rw [Real.sin_sub, Complex.cos_arg hz, hsin_arg]
        have hre : z.re = a + b * Real.cos θ := rfl
        rw [hre]
        field_simp
        ring
      have hsin_sub_pos : 0 < Real.sin (θ - Complex.arg z) := by
        rw [hsin_sub]
        exact div_pos (mul_pos ha_pos hsin) hnorm
      have harg_lt : Complex.arg z < θ := by
        by_contra hle
        push Not at hle
        have hdiff_le : θ - Complex.arg z ≤ 0 := by linarith
        have hdiff_ge : -Real.pi ≤ θ - Complex.arg z := by
          have := harg_mem.2
          linarith [Real.pi_pos]
        have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le hdiff_le hdiff_ge
        linarith
      refine ⟨(‖z‖, Complex.arg z), ⟨hnorm, harg_pos, harg_lt⟩, ?_⟩
      rw [polarCoord_symm_apply]
      ext
      · dsimp only
        rw [Complex.cos_arg hz]
        have hre : z.re = a + b * Real.cos θ := rfl
        rw [hre]
        field_simp
      · dsimp only
        rw [hsin_arg]
        field_simp

private theorem coneSet_ae_eq_sector {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    coneSet θ =ᵐ[MeasureTheory.volume] polarCoord.symm '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 θ) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  rw [MeasureTheory.ae_eq_set]
  constructor
  · apply MeasureTheory.measure_mono_null (coneSet_diff_sector_subset hθ0 hθπ)
    rw [MeasureTheory.measure_union_null_iff]
    constructor
    · exact line_volume_zero ((1, 0) : ℝ × ℝ) (by simp)
    · exact line_volume_zero (Real.cos θ, Real.sin θ) (by
        intro hzero
        have h1 : Real.cos θ = 0 := congrArg Prod.fst hzero
        have h2 : Real.sin θ = 0 := congrArg Prod.snd hzero
        have := Real.cos_sq_add_sin_sq θ
        rw [h1, h2] at this
        norm_num at this)
  · apply MeasureTheory.measure_mono_null _
      (MeasureTheory.measure_empty (μ := MeasureTheory.volume))
    intro p hp
    exact (hp.2 (sector_subset_coneSet hθ0 hθπ hp.1)).elim

private theorem gaussianMass_coneSet {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    (∫⁻ p in coneSet θ, coordGaussian p) = radialPolarFactor * ENNReal.ofReal θ := by
  rw [MeasureTheory.setLIntegral_congr (coneSet_ae_eq_sector hθ0 hθπ)]
  exact coordGaussian_polarSector hθ0 hθπ

end SectorAE

section CoordinateTransport
variable {Plane : Type*} [NormedAddCommGroup Plane] [InnerProductSpace ℝ Plane]
    [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane]

private noncomputable def coordEquiv (b : OrthonormalBasis (Fin 2) ℝ Plane) : Plane ≃ᵐ ℝ × ℝ :=
  b.measurableEquiv.trans ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    MeasurableEquiv.finTwoArrow)

omit [FiniteDimensional ℝ Plane] in
private theorem coordEquiv_apply (b : OrthonormalBasis (Fin 2) ℝ Plane) (x : Plane) :
    coordEquiv b x = coordOfBasis b x := rfl

private theorem coordOfBasis_measurePreserving (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    MeasureTheory.MeasurePreserving (coordOfBasis b) MeasureTheory.volume MeasureTheory.volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp b.measurePreserving_repr)

omit [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane] in
private theorem coordOfBasis_norm_sq (b : OrthonormalBasis (Fin 2) ℝ Plane) (x : Plane) :
    (coordOfBasis b x).1 ^ 2 + (coordOfBasis b x).2 ^ 2 = ‖x‖ ^ 2 := by
  have hnorm : ‖b.repr x‖ = ‖x‖ := LinearIsometryEquiv.norm_map b.repr x
  rw [EuclideanSpace.norm_eq] at hnorm
  have hsum : (∑ i, ‖b.repr x i‖ ^ 2) = ‖x‖ ^ 2 := by
    rw [← hnorm, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Fin.sum_univ_two] at hsum
  simpa [coordOfBasis, Real.norm_eq_abs, sq_abs] using hsum

private theorem gaussianMass_coord_image (b : OrthonormalBasis (Fin 2) ℝ Plane)
    {W : Set Plane} (hW : MeasurableSet W) :
    (∫⁻ p in coordOfBasis b '' W, coordGaussian p) =
      ∫⁻ v in W, ENNReal.ofReal (Real.exp (-‖v‖ ^ 2)) := by
  have hemb : MeasurableEmbedding (coordOfBasis b) :=
    (coordEquiv b).measurableEmbedding
  have hmp := coordOfBasis_measurePreserving b
  have himage : MeasurableSet (coordOfBasis b '' W) := hemb.measurableSet_image.mpr hW
  have hind : (∫⁻ p in coordOfBasis b '' W, coordGaussian p) =
      ∫⁻ p, (coordOfBasis b '' W).indicator coordGaussian p :=
    (MeasureTheory.lintegral_indicator himage coordGaussian).symm
  rw [hind]
  have htrans := hmp.lintegral_comp_emb hemb
    ((coordOfBasis b '' W).indicator coordGaussian)
  rw [← htrans]
  have hpoint : ∀ v : Plane, (coordOfBasis b '' W).indicator coordGaussian (coordOfBasis b v) =
      W.indicator (fun v : Plane => ENNReal.ofReal (Real.exp (-‖v‖ ^ 2))) v := by
    intro v
    by_cases hv : v ∈ W
    · rw [Set.indicator_of_mem hv,
        Set.indicator_of_mem (Set.mem_image_of_mem (coordOfBasis b) hv)]
      unfold coordGaussian
      rw [coordOfBasis_norm_sq]
    · rw [Set.indicator_of_notMem hv]
      apply Set.indicator_of_notMem
      rintro ⟨u, hu, hEq⟩
      apply hv
      have hinj : Function.Injective (coordOfBasis b) := by
        intro a c hac
        apply b.repr.injective
        ext i
        fin_cases i
        · exact congrArg Prod.fst hac
        · exact congrArg Prod.snd hac
      rwa [hinj hEq] at hu
  rw [MeasureTheory.lintegral_congr hpoint, MeasureTheory.lintegral_indicator hW]


end CoordinateTransport

section PlanarWedge

variable {Plane : Type*} [NormedAddCommGroup Plane] [InnerProductSpace ℝ Plane]
    [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane]
    [Fact (Module.finrank ℝ Plane = 2)]

omit [MeasurableSpace Plane] [BorelSpace Plane] in
private theorem exists_orientation_areaForm_eq {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ o : Orientation ℝ Plane (Fin 2),
      o.areaForm u v = Real.sin (InnerProductGeometry.angle u v) := by
  set θ := InnerProductGeometry.angle u v
  have hinner : inner ℝ u v = Real.cos θ := by
    rw [InnerProductGeometry.cos_angle, hu, hv, mul_one, div_one]
  let o₀ : Orientation ℝ Plane (Fin 2) :=
    (Module.finBasisOfFinrankEq ℝ Plane (Fact.out : Module.finrank ℝ Plane = 2)).orientation
  have hsq := o₀.inner_sq_add_areaForm_sq u v
  rw [hu, hv, hinner] at hsq
  have hfac : (o₀.areaForm u v - Real.sin θ) * (o₀.areaForm u v + Real.sin θ) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨o₀, by linarith⟩
  · refine ⟨-o₀, ?_⟩
    rw [Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply]
    linarith

private theorem solidAngle_hull_pair_of_norm_eq_one {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h0 : 0 < InnerProductGeometry.angle u v) (hπ : InnerProductGeometry.angle u v < Real.pi) :
    solidAngle ((PointedCone.hull ℝ {u, v} : PointedCone ℝ Plane) : Set Plane) =
      InnerProductGeometry.angle u v / (2 * Real.pi) := by
  classical
  set θ := InnerProductGeometry.angle u v with θ_def
  have : Nontrivial Plane :=
    Module.nontrivial_of_finrank_pos (by rw [(Fact.out : Module.finrank ℝ Plane = 2)]; norm_num)
  have hinner : inner ℝ u v = Real.cos θ := by
    rw [θ_def, InnerProductGeometry.cos_angle, hu, hv, mul_one, div_one]
  obtain ⟨o, harea⟩ := exists_orientation_areaForm_eq hu hv
  set b := adaptedBasis o hu with b_def
  rw [solidAngle_eq_gaussian_ratio (measurableSet_hull_pair u v) (isConeAtOrigin_pointedCone _)]
  have hnum : gaussianMass ((PointedCone.hull ℝ {u, v} : PointedCone ℝ Plane) : Set Plane) =
      radialPolarFactor * ENNReal.ofReal θ := by
    unfold gaussianMass
    rw [← gaussianMass_coord_image b (measurableSet_hull_pair u v),
      coord_image_hull_pair o hu hinner harea]
    exact gaussianMass_coneSet h0 hπ
  have hden : gaussianMass (Set.univ : Set Plane) =
      radialPolarFactor * ENNReal.ofReal (2 * Real.pi) := by
    unfold gaussianMass
    have himage : coordOfBasis b '' (Set.univ : Set Plane) = Set.univ := by
      have hfun : coordOfBasis b = coordEquiv b := funext (coordEquiv_apply b)
      rw [hfun]
      exact Set.image_univ_of_surjective (coordEquiv b).surjective
    rw [← gaussianMass_coord_image b MeasurableSet.univ, himage, MeasureTheory.setLIntegral_univ]
    exact coordGaussian_total
  rw [hnum, hden, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0.le,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  obtain ⟨hRpos, hRtop⟩ := radialPolarFactor_pos_ne_top
  rw [mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.mpr ⟨hRpos.ne', hRtop⟩)]

/-- **Solid angle of a planar wedge.** In a two-dimensional real inner product space, the wedge
`PointedCone.hull ℝ {u, v}` (the vectors `a • u + b • v`, `a, b ≥ 0`) spanned by nonzero vectors
`u, v` with `0 < angle u v < π` has normalised solid angle `angle u v / (2 * π)`. -/
theorem solidAngle_hull_pair {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : 0 < InnerProductGeometry.angle u v) (hπ : InnerProductGeometry.angle u v < Real.pi) :
    solidAngle ((PointedCone.hull ℝ {u, v} : PointedCone ℝ Plane) : Set Plane) =
      InnerProductGeometry.angle u v / (2 * Real.pi) := by
  have hu' : 0 < ‖u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hu)
  have hv' : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv)
  have hangle : InnerProductGeometry.angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) =
      InnerProductGeometry.angle u v := by
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hu',
      InnerProductGeometry.angle_smul_right_of_pos _ _ hv']
  have hnu : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu
  have hnv : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
  rw [← hull_pair_smul_smul u v hu' hv', ← hangle]
  exact solidAngle_hull_pair_of_norm_eq_one hnu hnv (hangle ▸ h0) (hangle ▸ hπ)

end PlanarWedge

section DihedralWedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Solid angle of a dihedral wedge.** Let `K` be a submodule of a finite-dimensional real inner
product space whose orthogonal complement `Kᗮ` is two-dimensional, and let `u, v ∈ Kᗮ` be nonzero
with `0 < angle u v < π`. The set of vectors whose orthogonal projection to `Kᗮ` lies in the wedge
`PointedCone.hull ℝ {u, v}` has normalised solid angle `angle u v / (2 * π)`. -/
theorem solidAngle_preimage_hull_pair (K : Submodule ℝ E) (hK : Module.finrank ℝ Kᗮ = 2)
    {u v : Kᗮ} (hu : u ≠ 0) (hv : v ≠ 0) (h0 : 0 < InnerProductGeometry.angle u v)
    (hπ : InnerProductGeometry.angle u v < Real.pi) :
    solidAngle (Kᗮ.orthogonalProjectionOnto ⁻¹'
        ((PointedCone.hull ℝ {u, v} : PointedCone ℝ Kᗮ) : Set Kᗮ)) =
      InnerProductGeometry.angle u v / (2 * Real.pi) := by
  have : Fact (Module.finrank ℝ Kᗮ = 2) := ⟨hK⟩
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos (by rw [hK]; norm_num)
  rw [solidAngle_productCone (measurableSet_hull_pair u v) (isConeAtOrigin_pointedCone _)]
  exact solidAngle_hull_pair hu hv h0 hπ

end DihedralWedge

end MathlibExt
