/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The one-third power law is motion at constant equi-affine speed

Euclidean speed, curvature, equi-affine speed, equi-affine arc length, radius of
curvature and angular velocity of planar hand trajectories, and, for a `C^2`
trajectory on a nonempty interval `[t₀, t₁]` with positive speed and curvature
and a gain `G > 0`, the equivalence of the following conditions, each holding
at every point of the interval: constant equi-affine speed `σ̇ ≡ G`, the
one-third power law, the two-thirds power law and `κv^3 ≡ G^3`, with invariance
of the equi-affine speed and arc length on the interval under maps
`x ↦ Mx + c` with `det M = 1`.

Source: T. Flash and A. A. Handzel, "Affine differential geometry analysis of
human arm movements", Biological Cybernetics 96(6) (2007), 577-601,
https://doi.org/10.1007/s00422-007-0145-5; F. Lacquaniti, C. Terzuolo and
P. Viviani, "The law relating the kinematic and figural aspects of drawing
movements", Acta Psychologica 54 (1983), 115-130.
-/

@[expose] public section

namespace WantedExt.Biology.OneThirdPowerLawWanted

open Matrix

/-- Determinant of two plane vectors, `u 0 * v 1 - u 1 * v 0`. -/
noncomputable def planarDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Matrix.det ![![u 0, u 1], ![v 0, v 1]]

/-- Affine image `t ↦ M x(t) + c` of a plane trajectory, for a real 2×2 matrix `M` and a
vector `c`; an equi-affine image when `det M = 1`. -/
noncomputable def affineImage (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun t => WithLp.toLp 2 (M *ᵥ x t) + c

/-- Euclidean speed `v(t) = |ẋ(t)|` of a plane trajectory on `[t₀, t₁]`,
with the derivative taken within the interval. -/
noncomputable def speed (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  ‖derivWithin x (Set.Icc t₀ t₁) t‖

/-- Second time derivative `ẍ(t)` of a plane trajectory on `[t₀, t₁]`,
with derivatives taken within the interval. -/
noncomputable def accel (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  derivWithin (fun s => derivWithin x (Set.Icc t₀ t₁) s) (Set.Icc t₀ t₁) t

/-- Unsigned Euclidean curvature `κ(t) = |det(ẋ(t), ẍ(t))| / v(t)^3` (taken to be 0 where
`v(t) = 0`). -/
noncomputable def curvature (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  |planarDet (derivWithin x (Set.Icc t₀ t₁) t) (accel x t₀ t₁ t)| / (speed x t₀ t₁ t) ^ 3

/-- Equi-affine speed `σ̇(t) = |det(ẋ(t), ẍ(t))|^(1/3)`. -/
noncomputable def equiAffineSpeed (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  |planarDet (derivWithin x (Set.Icc t₀ t₁) t) (accel x t₀ t₁ t)| ^ (1 / 3 : ℝ)

/-- Equi-affine arc length `σ(t) = ∫_{t₀}^t σ̇(τ) dτ`, the integral of the
equi-affine speed over `[t₀, t]`. -/
noncomputable def equiAffineLength (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  ∫ τ in t₀..t, equiAffineSpeed x t₀ t₁ τ

/-- Radius of curvature `ρ(t) = 1 / κ(t)` (taken to be 0 where `κ(t) = 0`). -/
noncomputable def radius (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  (curvature x t₀ t₁ t)⁻¹

/-- Angular velocity `A(t) = κ(t) v(t)` of the tangent. -/
noncomputable def angularVelocity (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) : ℝ :=
  curvature x t₀ t₁ t * speed x t₀ t₁ t

private theorem euclideanLin_apply (M : Matrix (Fin 2) (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) y
      = WithLp.toLp 2 (M *ᵥ y) := rfl

private theorem euclideanLin_idx (M : Matrix (Fin 2) (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) y) i
      = M i 0 * y 0 + M i 1 * y 1 := by
  simp only [euclideanLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

private theorem planarDet_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDet u v = u 0 * v 1 - u 1 * v 0 :=
  Matrix.det_fin_two_of _ _ _ _

private theorem planarDet_euclideanLin (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDet (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) u)
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) v)
      = planarDet u v := by
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have e1 := euclideanLin_idx M u 0
  have e2 := euclideanLin_idx M u 1
  have e3 := euclideanLin_idx M v 0
  have e4 := euclideanLin_idx M v 1
  rw [planarDet_eq, planarDet_eq, e1, e2, e3, e4]
  have key : (M 0 0 * u 0 + M 0 1 * u 1) * (M 1 0 * v 0 + M 1 1 * v 1) -
      (M 1 0 * u 0 + M 1 1 * u 1) * (M 0 0 * v 0 + M 0 1 * v 1)
      = M.det * (u 0 * v 1 - u 1 * v 0) := by rw [hdet]; ring
  rw [key, hM, one_mul]

private theorem derivWithin_affineImage (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (t₀ t₁ t : ℝ) (ht : t ∈ Set.Icc t₀ t₁)
    (hx : ContDiffOn ℝ 2 x (Set.Icc t₀ t₁)) (hlt : t₀ < t₁) :
    derivWithin (affineImage M c x) (Set.Icc t₀ t₁) t
      = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
        (derivWithin x (Set.Icc t₀ t₁) t) := by
  have hu : UniqueDiffWithinAt ℝ (Set.Icc t₀ t₁) t :=
    (uniqueDiffOn_Icc hlt).uniqueDiffWithinAt ht
  obtain ⟨f', hf'⟩ := (hx.differentiableOn (by decide)) t ht
  have hA : HasFDerivAt (fun y => LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin M) y)
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) (x t) :=
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).hasFDerivAt
  have hcomp := (hA.add_const c).comp_hasFDerivWithinAt t hf'
  have h1 : fderivWithin ℝ (affineImage M c x) (Set.Icc t₀ t₁) t
      = (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin M)).comp f' := hcomp.fderivWithin hu
  have h2 : fderivWithin ℝ x (Set.Icc t₀ t₁) t = f' := hf'.fderivWithin hu
  simp only [derivWithin, h1, h2, ContinuousLinearMap.comp_apply]

private theorem accel_affineImage (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (x : ℝ → EuclideanSpace ℝ (Fin 2))
    (t₀ t₁ t : ℝ) (ht : t ∈ Set.Icc t₀ t₁)
    (hx : ContDiffOn ℝ 2 x (Set.Icc t₀ t₁)) (hlt : t₀ < t₁) :
    accel (affineImage M c x) t₀ t₁ t
      = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
        (accel x t₀ t₁ t) := by
  have hu : UniqueDiffWithinAt ℝ (Set.Icc t₀ t₁) t :=
    (uniqueDiffOn_Icc hlt).uniqueDiffWithinAt ht
  have hcongr : Set.EqOn (fun s => derivWithin (affineImage M c x) (Set.Icc t₀ t₁) s)
      (fun s => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
        (derivWithin x (Set.Icc t₀ t₁) s)) (Set.Icc t₀ t₁) := by
    intro s hs
    exact derivWithin_affineImage M c x t₀ t₁ s hs hx hlt
  have h1 : derivWithin (fun s => derivWithin (affineImage M c x) (Set.Icc t₀ t₁) s)
      (Set.Icc t₀ t₁) t
      = derivWithin (fun s => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
        (derivWithin x (Set.Icc t₀ t₁) s))
        (Set.Icc t₀ t₁) t :=
    derivWithin_congr hcongr (hcongr ht)
  have hcd : ContDiffOn ℝ 1 (derivWithin x (Set.Icc t₀ t₁)) (Set.Icc t₀ t₁) :=
    hx.derivWithin (uniqueDiffOn_Icc hlt) (by decide)
  obtain ⟨f', hf'⟩ := (hcd.differentiableOn (by decide)) t ht
  have hA : HasFDerivAt (fun y => LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin M) y)
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M))
      (derivWithin x (Set.Icc t₀ t₁) t) :=
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).hasFDerivAt
  have hcomp := hA.comp_hasFDerivWithinAt t hf'
  have h2 : fderivWithin ℝ (fun s => LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin M) (derivWithin x (Set.Icc t₀ t₁) s))
      (Set.Icc t₀ t₁) t = (LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin M)).comp f' := hcomp.fderivWithin hu
  have h3 : fderivWithin ℝ (fun s => derivWithin x (Set.Icc t₀ t₁) s)
      (Set.Icc t₀ t₁) t = f' := hf'.fderivWithin hu
  simp only [accel, h1]
  change fderivWithin ℝ (fun s => LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin M) (derivWithin x (Set.Icc t₀ t₁) s))
      (Set.Icc t₀ t₁) t 1
    = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
      (fderivWithin ℝ (fun s => derivWithin x (Set.Icc t₀ t₁) s)
      (Set.Icc t₀ t₁) t 1)
  rw [h2, h3, ContinuousLinearMap.comp_apply]

private theorem not_uniqueDiffWithinAt_singleton (a : ℝ) :
    ¬UniqueDiffWithinAt ℝ ({a} : Set ℝ) a := by
  rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
  simp

private theorem derivWithin_singleton_zero (y : ℝ → EuclideanSpace ℝ (Fin 2))
    (a t : ℝ) (ht : t ∈ Set.Icc a a) :
    derivWithin y (Set.Icc a a) t = 0 := by
  have ht0 : t = a := by
    rw [Set.mem_Icc] at ht
    exact le_antisymm ht.2 ht.1
  rw [ht0]
  have hsU : ¬UniqueDiffWithinAt ℝ (Set.Icc a a) a := by
    rw [Set.Icc_self]
    exact not_uniqueDiffWithinAt_singleton a
  have hz := fderivWithin_zero_of_not_uniqueDiffWithinAt (f := y) hsU
  simp only [derivWithin, hz, zero_apply]

private theorem curvature_eq_div (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ t : ℝ) :
    curvature x t₀ t₁ t
      = |planarDet (derivWithin x (Set.Icc t₀ t₁) t) (accel x t₀ t₁ t)|
        / (speed x t₀ t₁ t) ^ 3 := rfl

private theorem core4 {D v k G : ℝ} (hv : 0 < v) (hk : 0 < k) (hG : 0 < G)
    (hkD : k = D / v ^ 3) : D ^ (1 / 3 : ℝ) = G ↔ k * v ^ 3 = G ^ 3 := by
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hv)
  have hD : D = k * v ^ 3 := (div_eq_iff hv3).mp hkD.symm
  have hDpos : 0 < D := by
    rw [hD]
    exact mul_pos hk (pow_pos hv 3)
  have h13 : (1 / 3 : ℝ) = ((((3 : ℕ)) : ℝ))⁻¹ := by rw [one_div]; norm_num
  constructor
  · intro h
    have h3 : (D ^ (1 / 3 : ℝ)) ^ 3 = G ^ 3 := by rw [h]
    rw [h13, Real.rpow_inv_natCast_pow (n := 3) hDpos.le (by norm_num)] at h3
    rw [← hD]
    exact h3
  · intro h
    rw [hD, h, h13]
    exact Real.pow_rpow_inv_natCast (n := 3) hG.le (by norm_num)

private theorem core1 {D v k G : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hkD : k = D / v ^ 3) :
    D ^ (1 / 3 : ℝ) = G ↔ v = G * k ^ (-1 / 3 : ℝ) := by
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt hv)
  have hD : D = k * v ^ 3 := (div_eq_iff hv3).mp hkD.symm
  have h13 : (1 / 3 : ℝ) = ((((3 : ℕ)) : ℝ))⁻¹ := by rw [one_div]; norm_num
  have e1 : D ^ (1 / 3 : ℝ) = k ^ (1 / 3 : ℝ) * v := by
    rw [hD, Real.mul_rpow hk.le (pow_nonneg hv.le 3)]
    congr 1
    rw [h13]
    exact Real.pow_rpow_inv_natCast (n := 3) hv.le (by norm_num)
  have hneg : (-1 / 3 : ℝ) = -((1 / 3 : ℝ)) := by ring
  have krw : k ^ (-1 / 3 : ℝ) = (k ^ (1 / 3 : ℝ))⁻¹ := by
    rw [hneg, Real.rpow_neg hk.le]
  have hk13 : k ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hk _)
  constructor
  · intro h
    rw [e1] at h
    have hKv : v * k ^ (1 / 3 : ℝ) = G := by linear_combination h
    rw [krw, ← hKv, mul_assoc, mul_inv_cancel₀ hk13, mul_one]
  · intro h
    rw [e1, h, krw]
    calc k ^ (1 / 3 : ℝ) * (G * (k ^ (1 / 3 : ℝ))⁻¹)
        = G * (k ^ (1 / 3 : ℝ) * (k ^ (1 / 3 : ℝ))⁻¹) := by ring
      _ = G := by rw [mul_inv_cancel₀ hk13, mul_one]

private theorem coreRho {v k G : ℝ} (hk : 0 < k) :
    (v = G * k ^ (-1 / 3 : ℝ)) ↔ (v = G * (k⁻¹) ^ (1 / 3 : ℝ)) := by
  have rhow : (k⁻¹) ^ (1 / 3 : ℝ) = k ^ (-1 / 3 : ℝ) := by
    rw [Real.inv_rpow hk.le, ← Real.rpow_neg hk.le]
    congr 1
    ring
  rw [rhow]

private theorem core2 {v k G : ℝ} (hk : 0 < k) :
    (v = G * k ^ (-1 / 3 : ℝ)) ↔ (k * v = G * k ^ (2 / 3 : ℝ)) := by
  have hadd : (2 / 3 : ℝ) = 1 + (-1 / 3) := by ring
  have ktwo : k ^ (2 / 3 : ℝ) = k * k ^ (-1 / 3 : ℝ) := by
    rw [hadd, Real.rpow_add hk, Real.rpow_one]
  constructor
  · intro h
    rw [h, ktwo]
    ring
  · intro h
    rw [ktwo] at h
    have hkne : k ≠ 0 := ne_of_gt hk
    have h2 : k * v = k * (G * k ^ (-1 / 3 : ℝ)) := by
      rw [h]
      ring
    exact mul_left_cancel₀ hkne h2

private theorem iff1_point {D v k G : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hkD : k = D / v ^ 3) :
    D ^ (1 / 3 : ℝ) = G
      ↔ (v = G * k ^ (-1 / 3 : ℝ) ∧ v = G * (k⁻¹) ^ (1 / 3 : ℝ)) := by
  rw [core1 hv hk hkD]
  constructor
  · intro h
    exact ⟨h, (coreRho hk).mp h⟩
  · intro h
    exact h.1

private theorem iff2_point {v k G : ℝ} (hk : 0 < k) :
    (v = G * k ^ (-1 / 3 : ℝ) ∧ v = G * (k⁻¹) ^ (1 / 3 : ℝ))
      ↔ (k * v = k * v ∧ k * v = G * k ^ (2 / 3 : ℝ)) := by
  constructor
  · intro h
    exact ⟨rfl, (core2 hk).mp h.1⟩
  · intro h
    have hQ := (core2 hk).mpr h.2
    exact ⟨hQ, (coreRho hk).mp hQ⟩

private theorem iff3_point {D v k G : ℝ} (hv : 0 < v) (hk : 0 < k) (hG : 0 < G)
    (hkD : k = D / v ^ 3) :
    (k * v = k * v ∧ k * v = G * k ^ (2 / 3 : ℝ)) ↔ k * v ^ 3 = G ^ 3 := by
  have hRP : (k * v = G * k ^ (2 / 3 : ℝ)) ↔ (k * v ^ 3 = G ^ 3) :=
    (core2 hk).symm.trans ((core1 hv hk hkD).symm.trans (core4 hv hk hG hkD))
  constructor
  · intro h
    exact hRP.mp h.2
  · intro h
    exact ⟨rfl, hRP.mpr h⟩

/-- **The one-third power law is motion at constant equi-affine speed**
(Flash and Handzel 2007, Sect. 3.5, Proposition). Let `x` be a `C^2` planar hand
trajectory on `[t₀, t₁]` with speed `v(t) = |ẋ(t)| > 0` and curvature `κ(t) > 0`
(derivatives within the interval). For any constant `G > 0` the following are
equivalent: the equi-affine speed is constant, `σ̇ ≡ G`; the one-third power law
`v = G κ^(-1/3) = G ρ^(1/3)`; the two-thirds power law `A = κv = G κ^(2/3)`; and
`κv^3 ≡ G^3`. Moreover the equi-affine speed `σ̇` and the equi-affine arc length
`σ` are invariant under every equi-affine map `x ↦ Mx + c` with `det M = 1`.
The source identity `A = κv` is taken as the definition of `angularVelocity`,
and `ρ = 1/κ` as the definition of `radius`. The interval is assumed nonempty
(`t₀ ≤ t₁`), as the source's time interval presupposes.

Sources: T. Flash and A. A. Handzel, "Affine differential geometry analysis of
human arm movements", Biological Cybernetics 96(6) (2007), 577-601,
https://doi.org/10.1007/s00422-007-0145-5; F. Lacquaniti, C. Terzuolo and
P. Viviani, "The law relating the kinematic and figural aspects of drawing
movements", Acta Psychologica 54 (1983), 115-130. -/
public theorem oneThirdPowerLaw_equiv
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ G : ℝ)
    (ht : t₀ ≤ t₁)
    (hx : ContDiffOn ℝ 2 x (Set.Icc t₀ t₁))
    (hv : ∀ t ∈ Set.Icc t₀ t₁, 0 < speed x t₀ t₁ t)
    (hκ : ∀ t ∈ Set.Icc t₀ t₁, 0 < curvature x t₀ t₁ t)
    (hG : 0 < G) :
    ((∀ t ∈ Set.Icc t₀ t₁, equiAffineSpeed x t₀ t₁ t = G)
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        speed x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (-1 / 3 : ℝ) ∧
        speed x t₀ t₁ t = G * (radius x t₀ t₁ t) ^ (1 / 3 : ℝ)))
    ∧ (((∀ t ∈ Set.Icc t₀ t₁,
        speed x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (-1 / 3 : ℝ) ∧
        speed x t₀ t₁ t = G * (radius x t₀ t₁ t) ^ (1 / 3 : ℝ))
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        angularVelocity x t₀ t₁ t = curvature x t₀ t₁ t * speed x t₀ t₁ t ∧
        angularVelocity x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (2 / 3 : ℝ)))
    ∧ (((∀ t ∈ Set.Icc t₀ t₁,
        angularVelocity x t₀ t₁ t = curvature x t₀ t₁ t * speed x t₀ t₁ t ∧
        angularVelocity x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (2 / 3 : ℝ))
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        curvature x t₀ t₁ t * (speed x t₀ t₁ t) ^ 3 = G ^ 3))
    ∧ (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2)),
        M.det = 1 →
        (∀ t ∈ Set.Icc t₀ t₁,
          equiAffineSpeed (affineImage M c x) t₀ t₁ t
            = equiAffineSpeed x t₀ t₁ t)
        ∧ (∀ t ∈ Set.Icc t₀ t₁,
          equiAffineLength (affineImage M c x) t₀ t₁ t
            = equiAffineLength x t₀ t₁ t)))) := by
  have lift1 : (∀ t ∈ Set.Icc t₀ t₁, equiAffineSpeed x t₀ t₁ t = G)
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        speed x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (-1 / 3 : ℝ) ∧
        speed x t₀ t₁ t = G * (radius x t₀ t₁ t) ^ (1 / 3 : ℝ)) := by
    constructor
    · intro h t htmem
      exact (iff1_point (hv t htmem) (hκ t htmem)
        (curvature_eq_div x t₀ t₁ t)).mp (h t htmem)
    · intro h t htmem
      exact (iff1_point (hv t htmem) (hκ t htmem)
        (curvature_eq_div x t₀ t₁ t)).mpr (h t htmem)
  have lift2 : (∀ t ∈ Set.Icc t₀ t₁,
        speed x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (-1 / 3 : ℝ) ∧
        speed x t₀ t₁ t = G * (radius x t₀ t₁ t) ^ (1 / 3 : ℝ))
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        angularVelocity x t₀ t₁ t = curvature x t₀ t₁ t * speed x t₀ t₁ t ∧
        angularVelocity x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (2 / 3 : ℝ)) := by
    constructor
    · intro h t htmem
      exact (iff2_point (hκ t htmem)).mp (h t htmem)
    · intro h t htmem
      exact (iff2_point (hκ t htmem)).mpr (h t htmem)
  have lift3 : (∀ t ∈ Set.Icc t₀ t₁,
        angularVelocity x t₀ t₁ t = curvature x t₀ t₁ t * speed x t₀ t₁ t ∧
        angularVelocity x t₀ t₁ t = G * (curvature x t₀ t₁ t) ^ (2 / 3 : ℝ))
      ↔ (∀ t ∈ Set.Icc t₀ t₁,
        curvature x t₀ t₁ t * (speed x t₀ t₁ t) ^ 3 = G ^ 3) := by
    constructor
    · intro h t htmem
      exact (iff3_point (hv t htmem) (hκ t htmem) hG
        (curvature_eq_div x t₀ t₁ t)).mp (h t htmem)
    · intro h t htmem
      exact (iff3_point (hv t htmem) (hκ t htmem) hG
        (curvature_eq_div x t₀ t₁ t)).mpr (h t htmem)
  have invar : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2)),
      M.det = 1 →
      (∀ t ∈ Set.Icc t₀ t₁,
        equiAffineSpeed (affineImage M c x) t₀ t₁ t
          = equiAffineSpeed x t₀ t₁ t)
      ∧ (∀ t ∈ Set.Icc t₀ t₁,
        equiAffineLength (affineImage M c x) t₀ t₁ t
          = equiAffineLength x t₀ t₁ t) := by
    intro M c hM
    rcases lt_or_eq_of_le ht with hlt | heq
    · have hspeed : ∀ t ∈ Set.Icc t₀ t₁,
          equiAffineSpeed (affineImage M c x) t₀ t₁ t
            = equiAffineSpeed x t₀ t₁ t := by
        intro t htmem
        have hd := derivWithin_affineImage M c x t₀ t₁ t htmem hx hlt
        have ha := accel_affineImage M c x t₀ t₁ t htmem hx hlt
        have hp := planarDet_euclideanLin M hM (derivWithin x (Set.Icc t₀ t₁) t)
          (accel x t₀ t₁ t)
        simp only [equiAffineSpeed, hd, ha, hp]
      refine ⟨hspeed, ?_⟩
      intro t htmem
      have h0t : t₀ ≤ t := (Set.mem_Icc.mp htmem).1
      have htt1 : t ≤ t₁ := (Set.mem_Icc.mp htmem).2
      simp only [equiAffineLength]
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [Set.uIcc_of_le h0t] at hτ
      have hτmem : τ ∈ Set.Icc t₀ t₁ := Set.mem_Icc.mpr
        ⟨(Set.mem_Icc.mp hτ).1, le_trans (Set.mem_Icc.mp hτ).2 htt1⟩
      exact hspeed τ hτmem
    · have hIcc : Set.Icc t₀ t₁ = Set.Icc t₀ t₀ := by rw [heq]
      have hz : ∀ (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ),
          t ∈ Set.Icc t₀ t₁ → derivWithin y (Set.Icc t₀ t₁) t = 0 := by
        intro y t htmem
        rw [hIcc]
        exact derivWithin_singleton_zero y t₀ t (hIcc ▸ htmem)
      have hspeed : ∀ t ∈ Set.Icc t₀ t₁,
          equiAffineSpeed (affineImage M c x) t₀ t₁ t
            = equiAffineSpeed x t₀ t₁ t := by
        intro t htmem
        have hz1 := hz (affineImage M c x) t htmem
        have hz2 := hz x t htmem
        have ha1 : accel (affineImage M c x) t₀ t₁ t = 0 :=
          hz (fun s => derivWithin (affineImage M c x) (Set.Icc t₀ t₁) s) t htmem
        have ha2 : accel x t₀ t₁ t = 0 :=
          hz (fun s => derivWithin x (Set.Icc t₀ t₁) s) t htmem
        simp only [equiAffineSpeed, hz1, hz2, ha1, ha2]
      refine ⟨hspeed, ?_⟩
      intro t htmem
      have hm := Set.mem_Icc.mp htmem
      have ht0 : t = t₀ := le_antisymm (by rw [heq]; exact hm.2) hm.1
      rw [ht0]
      simp only [equiAffineLength, intervalIntegral.integral_same]
  exact ⟨lift1, lift2, lift3, invar⟩

end WantedExt.Biology.OneThirdPowerLawWanted
