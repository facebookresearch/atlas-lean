/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import MathlibExt.MeasureTheory.Geometry.SphericalCoordinates


/-!
# Single-segment partition function

The unit sphere, its surface-area measure, and the continuous extension of `sinh φ / φ`
define the single-segment partition function. The sphere integral of the Boltzmann weight
for a unit direction equals `4 * Real.pi * sinhc φ`. Generalized polar coordinates relate
this integral to a unit-ball integral. An orthogonal reflection and spherical coordinates
reduce the ball integral to the elementary integral of `exp (φ * cos θ) * sin θ`.

Sources: W. Kuhn and F. Grün, "Beziehungen zwischen elastischen Konstanten und
Dehnungsdoppelbrechung hochelastischer Stoffe", Kolloid-Z. 101 (1942) 248–271; the derivation
as stated in A. Tokmakoff, *Concepts in Biophysical Chemistry* (open textbook, University of
Chicago), Section 9.3.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.FreelyJointedChainWanted

open MeasureTheory
open scoped RealInnerProductSpace

/-- The unit sphere `S²` of `ℝ³`. -/
abbrev Sphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The surface-area measure `σ` on `S²` (total mass `4π`). -/
noncomputable def sigma : Measure Sphere := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The function `S(φ) = sinh φ / φ`, extended by `S(0) = 1`. -/
noncomputable def sinhc (φ : ℝ) : ℝ := if φ = 0 then 1 else Real.sinh φ / φ

private lemma sigma_univ : sigma.real Set.univ = 4 * Real.pi := by
  rw [sigma, Measure.toSphere_real_apply_univ]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, measureReal_def,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private noncomputable def coord : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr
            (MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ))))))

private lemma coord_measurePreserving : MeasurePreserving coord volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurePreserving.id volume).prod
        ((volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurePreserving.id volume).prod
            (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))))))

private lemma coord_symm_apply (p : ℝ × ℝ × ℝ) :
    coord.symm p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := by
  ext i
  fin_cases i <;> rfl

private lemma radial_integral (e : EuclideanSpace ℝ (Fin 3)) (φ : ℝ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.exp (φ * (⟪x, e⟫ / ‖x‖))) =
        (∫ u : Sphere, Real.exp (φ * ⟪(u : EuclideanSpace ℝ (Fin 3)), e⟫) ∂sigma) / 3 := by
  let : IsFiniteMeasure sigma := by unfold sigma; infer_instance
  let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
    (Metric.ball 0 1).indicator (fun x => Real.exp (φ * (⟪x, e⟫ / ‖x‖)))
  let g : Sphere × Set.Ioi (0 : ℝ) → ℝ := fun p =>
    Real.exp (φ * ⟪(p.1 : EuclideanSpace ℝ (Fin 3)), e⟫) *
      (Set.Iio (⟨1, by simp⟩ : Set.Ioi (0 : ℝ))).indicator (fun _ => 1) p.2
  have hfg (x : ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ : Set _)) :
      f x = g (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) x) := by
    dsimp [f, g]
    rw [homeomorphUnitSphereProd_apply_fst_coe]
    simp only [Set.indicator_apply, Set.mem_Iio]
    change _ = Real.exp (φ * ⟪‖(x : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
      (x : EuclideanSpace ℝ (Fin 3)), e⟫) *
        (if ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) x).2 : ℝ) < 1
          then 1 else 0)
    rw [homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1
    · simp [Metric.mem_ball, dist_zero_right, hx, inner_smul_left, div_eq_mul_inv,
        mul_comm]
    · simp [Metric.mem_ball, dist_zero_right, hx]
  rw [← integral_indicator measurableSet_ball]
  change (∫ x, f x) = _
  rw [← restrict_compl_singleton (μ := volume) (0 : EuclideanSpace ℝ (Fin 3))]
  rw [← integral_subtype_comap (measurableSet_singleton _).compl f]
  simp_rw [hfg]
  rw [(volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd
    |>.integral_comp (Homeomorph.measurableEmbedding _) g]
  change (∫ p : Sphere × Set.Ioi (0 : ℝ), g p
    ∂sigma.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1))) = _
  dsimp only [g]
  rw [integral_prod_mul (fun u : Sphere =>
    Real.exp (φ * ⟪(u : EuclideanSpace ℝ (Fin 3)), e⟫))
    ((Set.Iio (⟨1, by simp⟩ : Set.Ioi (0 : ℝ))).indicator (fun _ => (1 : ℝ)))]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub]
  rw [integral_indicator measurableSet_Iio, integral_const,
    measureReal_def, Measure.restrict_apply_univ, Measure.volumeIoiPow_apply_Iio]
  norm_num [ENNReal.toReal_ofReal]
  ring

private lemma integral_exp_cos (φ : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, Real.exp (φ * Real.cos t) * Real.sin t) =
      2 * sinhc φ := by
  by_cases hφ : φ = 0
  · norm_num [hφ, sinhc]
  · have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (φ * Real.cos t) / (-φ))
        (Real.exp (φ * Real.cos t) * Real.sin t) t := by
      convert (((Real.hasDerivAt_cos t).const_mul φ).exp.div_const (-φ)) using 1
      field_simp
    have hi : IntervalIntegrable (fun t => Real.exp (φ * Real.cos t) * Real.sin t)
        volume 0 Real.pi := (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
          |>.mul Real.continuous_sin).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
    simp only [Real.cos_pi, Real.cos_zero, mul_neg_one, mul_one]
    rw [sinhc, ite_eq_right hφ, Real.sinh_eq]
    field_simp
    ring

private lemma ball_integral_direction (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1)
    (φ : ℝ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.exp (φ * (⟪x, e⟫ / ‖x‖))) =
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.exp (φ * (x 2 / ‖x‖)) := by
  let z : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ (e - z))ᗮ.reflection
  have hR : R e = z := Submodule.reflection_sub (by simpa [z] using he)
  have hi (x : EuclideanSpace ℝ (Fin 3)) : ⟪R x, e⟫ = x 2 := by
    rw [← R.symm_apply_apply e, R.inner_map_eq_flip, Submodule.reflection_symm, hR]
    simp [z, EuclideanSpace.inner_single_right]
  have ht := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
    ((Metric.ball 0 1).indicator (fun x => Real.exp (φ * (⟪x, e⟫ / ‖x‖))))
  rw [integral_indicator measurableSet_ball] at ht
  rw [← ht, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : ‖x‖ < 1 <;>
    simp [Metric.mem_ball, dist_zero_right, R.norm_map, hi, hx]

private lemma spherical_norm (r θ ψ : ℝ) (hr : 0 < r) :
    ‖WithLp.toLp 2 ![r * Real.sin θ * Real.cos ψ,
      r * Real.sin θ * Real.sin ψ, r * Real.cos θ]‖ = r := by
  apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero]
  calc
    _ = r ^ 2 * (Real.sin θ ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) +
        Real.cos θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]

private lemma axis_ball_integral (φ : ℝ) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.exp (φ * (x 2 / ‖x‖))) = 4 * Real.pi * sinhc φ / 3 := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := (Metric.ball 0 1).indicator
    (fun x => Real.exp (φ * (x 2 / ‖x‖)))
  let D : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 < 2 * Real.pi ∧
    0 < p.2.2 ∧ p.2.2 < Real.pi}
  let A : Set (ℝ × ℝ) := Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 Real.pi
  have hD : D = Set.Ioi (0 : ℝ) ×ˢ A := by
    ext p
    simp [D, A, and_assoc]
  have hDm : MeasurableSet D := by
    rw [hD]
    exact measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have ht : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Real.exp (φ * (x 2 / ‖x‖))) =
      ∫ p in D, (p.1 ^ 2 * Real.sin p.2.2) *
        f (WithLp.toLp 2 ![p.1 * Real.sin p.2.2 * Real.cos p.2.1,
          p.1 * Real.sin p.2.2 * Real.sin p.2.1, p.1 * Real.cos p.2.2]) := by
    rw [← integral_indicator measurableSet_ball]
    change (∫ x, f x) = _
    rw [← (coord_measurePreserving.symm).integral_comp coord.symm.measurableEmbedding f]
    simpa only [coord_symm_apply, smul_eq_mul] using
      (MathlibExt.MeasureTheory.Geometry.SphericalCoordinatesWanted.integral_comp_spherical_symm
        (fun p => f (coord.symm p))).symm
  rw [ht]
  have hs : (∫ p in D, (p.1 ^ 2 * Real.sin p.2.2) *
      f (WithLp.toLp 2 ![p.1 * Real.sin p.2.2 * Real.cos p.2.1,
        p.1 * Real.sin p.2.2 * Real.sin p.2.1, p.1 * Real.cos p.2.2])) =
      ∫ p in D, (Set.Iio (1 : ℝ)).indicator (fun r => r ^ 2) p.1 *
        (Real.exp (φ * Real.cos p.2.2) * Real.sin p.2.2) := by
    apply setIntegral_congr_fun hDm
    intro p hp
    have hn := spherical_norm p.1 p.2.2 p.2.1 hp.1
    by_cases hr : p.1 < 1
    · simp [f, Metric.mem_ball, dist_zero_right, hn, hr, hp.1.ne']
      ring
    · simp [f, Metric.mem_ball, dist_zero_right, hn, hr]
  rw [hs, hD]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (ℝ × ℝ)))]
  rw [integral_prod_mul ((Set.Iio (1 : ℝ)).indicator (fun r => r ^ 2))
    (fun q : ℝ × ℝ => Real.exp (φ * Real.cos q.2) * Real.sin q.2)]
  have hr : (∫ r in Set.Ioi (0 : ℝ),
      (Set.Iio (1 : ℝ)).indicator (fun r => r ^ 2) r) = 1 / 3 := by
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Set.Iio (1 : ℝ) ∩ Set.Ioi 0 = Set.Ioo 0 1 := by ext r; simp [and_comm]
    rw [hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    norm_num
  rw [hr]
  have ha : (∫ q in A, Real.exp (φ * Real.cos q.2) * Real.sin q.2) =
      2 * Real.pi * (2 * sinhc φ) := by
    dsimp only [A]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))]
    rw [integral_fun_snd (fun t : ℝ => Real.exp (φ * Real.cos t) * Real.sin t)]
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := Real.pi)),
      ← intervalIntegral.integral_of_le Real.pi_pos.le, integral_exp_cos]
    simp [measureReal_def, Real.pi_pos.le]
  rw [ha]
  ring

/-- **Single-segment partition function** (Tokmakoff, Section 9.3). For every unit vector
`e ∈ ℝ³` and every real `φ`, `∫_{S²} exp (φ u · e) dσ(u) = 4π S(φ)`, where
`S(φ) = sinh φ / φ` for `φ ≠ 0` and `S(0) = 1`. This corrects the cited section, which prints
`q_conf(f) = 2π sinh φ / φ` and, for `n` segments,
`q ≈ ∫ dr³ exp(∑_i (fℓ/k_B T) cos θ_i) = (∫_0^{2π} ∫_0^π exp[φ cos θ] sin θ dθ dϕ)^n`
`= (2π sinh(φ)/φ)^n`: the integral it displays equals `4π sinh φ / φ` per segment, since the
`θ`-integral is `2 sinh φ / φ`.

Source: Kuhn and Grün (1942); Tokmakoff, Section 9.3. -/
public theorem integral_exp_inner (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (φ : ℝ) :
    ∫ u : Sphere, Real.exp (φ * ⟪(u : EuclideanSpace ℝ (Fin 3)), e⟫) ∂sigma =
      4 * Real.pi * sinhc φ := by
  by_cases hφ : φ = 0
  · subst φ
    simpa [sinhc] using sigma_univ
  · have h := radial_integral e φ
    rw [ball_integral_direction e he φ, axis_ball_integral φ] at h
    linarith

end WantedExt.Biology.Biophysics.FreelyJointedChainWanted
