/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import MathlibExt.Topology.Knot.EuclideanLink

import Mathlib.Tactic.FinCases

/-!
# Axial ambient isotopies of Euclidean three-space

A smooth real function `φ` determines an explicit ambient isotopy which, at time `t`, rotates the
plane with first coordinate `x` through angle `t * φ x` around the first coordinate axis. The
first coordinate is fixed, so changing the sign of `t` gives the inverse map. This supplies a
concrete geometric primitive for turning a loop over inside a slab while its attaching arc lies on
the rotation axis.
-/

@[expose] public section

open MathlibExt.Geometry.Euclidean.Ropelength

namespace MathlibExt.Topology.Knot.Euclidean

/-- Rotation of Euclidean three-space through angle `θ` around the first coordinate axis.

Source: derived here. -/
noncomputable def rotateAroundFirstAxis (θ : ℝ) (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0,
    Real.cos θ * p 1 - Real.sin θ * p 2,
    Real.sin θ * p 1 + Real.cos θ * p 2]

@[simp] theorem rotateAroundFirstAxis_apply_zero (θ : ℝ) (p : R3) :
    rotateAroundFirstAxis θ p 0 = p 0 := by
  simp [rotateAroundFirstAxis, PiLp.toLp_apply]

@[simp] theorem rotateAroundFirstAxis_zero (p : R3) :
    rotateAroundFirstAxis 0 p = p := by
  ext i
  fin_cases i <;> simp [rotateAroundFirstAxis, PiLp.toLp_apply]

@[simp] theorem rotateAroundFirstAxis_pi (p : R3) :
    rotateAroundFirstAxis Real.pi p = WithLp.toLp 2 ![p 0, -p 1, -p 2] := by
  ext i
  fin_cases i <;> simp [rotateAroundFirstAxis, PiLp.toLp_apply]

@[simp] theorem rotateAroundFirstAxis_add (a b : ℝ) (p : R3) :
    rotateAroundFirstAxis a (rotateAroundFirstAxis b p) = rotateAroundFirstAxis (a + b) p := by
  ext i
  fin_cases i <;>
    simp [rotateAroundFirstAxis, PiLp.toLp_apply, Real.cos_add, Real.sin_add] <;> ring

/-- Rotation through a smoothly position-dependent angle. At time `t`, the plane with first
coordinate `x` rotates through angle `t * φ x`.

Source: derived here. -/
noncomputable def axialTwistMap (φ : ℝ → ℝ) (t : ℝ) (p : R3) : R3 :=
  rotateAroundFirstAxis (t * φ (p 0)) p

/-- Every axial twist fixes its rotation axis pointwise.

Source: derived here. -/
theorem axialTwistMap_eq_self_of_onAxis (φ : ℝ → ℝ) (t : ℝ) (p : R3)
    (hy : p 1 = 0) (hz : p 2 = 0) : axialTwistMap φ t p = p := by
  ext i
  fin_cases i <;> simp [axialTwistMap, rotateAroundFirstAxis, PiLp.toLp_apply, hy, hz]

/-- The axial-twist map is jointly smooth in time and position when its angle profile is
smooth.

Source: derived here. -/
theorem contDiff_uncurry_axialTwistMap (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (axialTwistMap φ)) := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => q.2 0)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 =>
      Real.cos (q.1 * φ (q.2 0)) * q.2 1 - Real.sin (q.1 * φ (q.2 0)) * q.2 2)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 =>
      Real.sin (q.1 * φ (q.2 0)) * q.2 1 + Real.cos (q.1 * φ (q.2 0)) * q.2 2)
    fun_prop

/-- **Axial twist ambient isotopy.** For a smooth angle profile `φ : ℝ → ℝ`, rotate the plane
with first coordinate `x` through angle `t * φ x` at time `t`. The inverse rotates it through the
negative angle.

Source: derived here. -/
noncomputable def AmbientIsotopy.axialTwist (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : AmbientIsotopy where
  H := axialTwistMap φ
  Hinv := axialTwistMap φ ∘ Neg.neg
  smooth := contDiff_uncurry_axialTwistMap φ hφ
  smooth_inv := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => axialTwistMap φ (-q.1) q.2)
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => -q.1) := by fun_prop
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × R3 => q.2) := by fun_prop
    exact (contDiff_uncurry_axialTwistMap φ hφ).comp (ht.prodMk hp)
  inv_left := by
    intro t p
    change axialTwistMap φ (-t) (axialTwistMap φ t p) = p
    rw [axialTwistMap, axialTwistMap, rotateAroundFirstAxis_apply_zero,
      rotateAroundFirstAxis_add]
    simp
  inv_right := by
    intro t p
    change axialTwistMap φ t (axialTwistMap φ (-t) p) = p
    rw [axialTwistMap, axialTwistMap, rotateAroundFirstAxis_apply_zero,
      rotateAroundFirstAxis_add]
    simp
  start := by
    funext p
    simp [axialTwistMap]

/-- The ambient half-turn around the first coordinate axis.

Source: derived here. -/
noncomputable def AmbientIsotopy.halfTurn : AmbientIsotopy :=
  AmbientIsotopy.axialTwist (fun _ => Real.pi) contDiff_const

@[simp] theorem AmbientIsotopy.halfTurn_one (p : R3) :
    AmbientIsotopy.halfTurn.H 1 p = rotateAroundFirstAxis Real.pi p := by
  simp [AmbientIsotopy.halfTurn, AmbientIsotopy.axialTwist, axialTwistMap]

/-- Reflection through the plane spanned by the first two coordinate axes.

Source: derived here. -/
noncomputable def reflectThird (p : R3) : R3 :=
  WithLp.toLp 2 ![p 0, p 1, -p 2]

@[simp] theorem reflectThird_reflectThird (p : R3) :
    reflectThird (reflectThird p) = p := by
  ext i
  fin_cases i <;> simp [reflectThird, PiLp.toLp_apply]

/-- Reflection through the first-two-coordinate plane is smooth.

Source: derived here. -/
theorem contDiff_reflectThird : ContDiff ℝ (⊤ : ℕ∞) reflectThird := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : R3 => p 0)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : R3 => p 1)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : R3 => -p 2)
    fun_prop

/-- The mirror image of a parametrized knot under reflection through the plane spanned by the
first two coordinate axes.

Source: derived here. -/
noncomputable def ParametrizedKnot.mirror (K : ParametrizedKnot) : ParametrizedKnot where
  curve := reflectThird ∘ K.curve
  smooth := contDiff_reflectThird.comp K.smooth
  periodic := by
    intro t
    simp only [Function.comp_apply, K.periodic]
  injOn := by
    intro a ha b hb hab
    apply K.injOn ha hb
    have h := congrArg reflectThird hab
    simpa only [Function.comp_apply, reflectThird_reflectThird] using h
  immersion := by
    intro t hzero
    have hR : DifferentiableAt ℝ reflectThird (K.curve t) :=
      contDiff_reflectThird.differentiable (by simp) _
    have hK : DifferentiableAt ℝ K.curve t :=
      K.smooth.differentiable (by simp) _
    have himage := hR.hasFDerivAt.comp_hasDerivAt t hK.hasDerivAt
    have himage_zero :
        (fderiv ℝ reflectThird (K.curve t)) (deriv K.curve t) = 0 := by
      rw [← himage.deriv]
      exact hzero
    have hback :=
      (contDiff_reflectThird.differentiable (by simp) (reflectThird (K.curve t))).hasFDerivAt
        |>.comp_hasDerivAt t himage
    have hcurves : reflectThird ∘ (reflectThird ∘ K.curve) = K.curve := by
      funext u
      exact reflectThird_reflectThird (K.curve u)
    have hback_deriv := hback.deriv
    rw [hcurves, himage_zero, map_zero] at hback_deriv
    exact K.immersion t hback_deriv

@[simp] theorem ParametrizedKnot.mirror_mirror (K : ParametrizedKnot) :
    K.mirror.mirror = K := by
  cases K
  rw [ParametrizedKnot.mk.injEq]
  funext t
  exact reflectThird_reflectThird _

/-- A compactly supported half-turn around the first coordinate axis. The planes whose first
coordinates lie in the closed inner ball are turned through `π` at time one, while planes outside
the outer ball are fixed throughout the isotopy.

Source: derived here. -/
noncomputable def AmbientIsotopy.compactAxialTurn (c rIn rOut : ℝ)
    (hrIn : 0 < rIn) (hradii : rIn < rOut) : AmbientIsotopy := by
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn, hradii⟩
  exact AmbientIsotopy.axialTwist (fun x => Real.pi * b x)
    (contDiff_const.mul b.contDiff)

/-- The compact axial turn is the identity outside its outer slab.

Source: derived here. -/
theorem AmbientIsotopy.compactAxialTurn_eq_self_of_le_dist
    (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hradii : rIn < rOut)
    (t : ℝ) (p : R3) (hp : rOut ≤ dist (p 0) c) :
    (AmbientIsotopy.compactAxialTurn c rIn rOut hrIn hradii).H t p = p := by
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn, hradii⟩
  have hb : b (p 0) = 0 := b.zero_of_le_dist hp
  change axialTwistMap (fun x => Real.pi * b x) t p = p
  simp [axialTwistMap, hb]

/-- At time one, the compact axial turn is a half-turn on its inner slab.

Source: derived here. -/
theorem AmbientIsotopy.compactAxialTurn_one_eq_rotate_of_mem_closedBall
    (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hradii : rIn < rOut)
    (p : R3) (hp : p 0 ∈ Metric.closedBall c rIn) :
    (AmbientIsotopy.compactAxialTurn c rIn rOut hrIn hradii).H 1 p =
      rotateAroundFirstAxis Real.pi p := by
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn, hradii⟩
  have hb : b (p 0) = 1 := b.one_of_mem_closedBall hp
  change axialTwistMap (fun x => Real.pi * b x) 1 p = rotateAroundFirstAxis Real.pi p
  simp [axialTwistMap, hb]

/-- The compact axial turn fixes its axis pointwise, including the attaching arcs of a loop.

Source: derived here. -/
theorem AmbientIsotopy.compactAxialTurn_eq_self_of_onAxis
    (c rIn rOut : ℝ) (hrIn : 0 < rIn) (hradii : rIn < rOut)
    (t : ℝ) (p : R3) (hy : p 1 = 0) (hz : p 2 = 0) :
    (AmbientIsotopy.compactAxialTurn c rIn rOut hrIn hradii).H t p = p := by
  let b : ContDiffBump c := ⟨rIn, rOut, hrIn, hradii⟩
  change axialTwistMap (fun x => Real.pi * b x) t p = p
  exact axialTwistMap_eq_self_of_onAxis _ _ _ hy hz

/-- The image of a parametrized knot under one time-slice of an ambient isotopy.

Source: derived here. -/
noncomputable def ParametrizedKnot.ambientImage (K : ParametrizedKnot)
    (Φ : AmbientIsotopy) (s : ℝ) : ParametrizedKnot where
  curve := Φ.H s ∘ K.curve
  smooth := by
    have hH : ContDiff ℝ (⊤ : ℕ∞) (Φ.H s) := by
      simpa only [id_eq, Function.comp_def, Function.uncurry_apply_pair] using
        Φ.smooth.comp (contDiff_const.prodMk contDiff_id)
    exact hH.comp K.smooth
  periodic := by
    intro t
    simp only [Function.comp_apply, K.periodic]
  injOn := by
    intro a ha b hb hab
    apply K.injOn ha hb
    have h := congrArg (Φ.Hinv s) hab
    simpa only [Function.comp_apply, Φ.inv_left] using h
  immersion := by
    intro t hzero
    have hH : DifferentiableAt ℝ (Φ.H s) (K.curve t) := by
      have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (Φ.H s) := by
        simpa only [id_eq, Function.comp_def, Function.uncurry_apply_pair] using
          Φ.smooth.comp (contDiff_const.prodMk contDiff_id)
      exact hsmooth.differentiable (by simp) _
    have hK : DifferentiableAt ℝ K.curve t :=
      K.smooth.differentiable (by simp) _
    have himage := hH.hasFDerivAt.comp_hasDerivAt t hK.hasDerivAt
    have himage_zero :
        (fderiv ℝ (Φ.H s) (K.curve t)) (deriv K.curve t) = 0 := by
      rw [← himage.deriv]
      exact hzero
    have hHinv : DifferentiableAt ℝ (Φ.Hinv s) (Φ.H s (K.curve t)) := by
      have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (Φ.Hinv s) := by
        simpa only [id_eq, Function.comp_def, Function.uncurry_apply_pair] using
          Φ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
      exact hsmooth.differentiable (by simp) _
    have hback := hHinv.hasFDerivAt.comp_hasDerivAt t himage
    have hcurves : Φ.Hinv s ∘ (Φ.H s ∘ K.curve) = K.curve := by
      funext u
      exact Φ.inv_left s (K.curve u)
    have hback_deriv := hback.deriv
    rw [hcurves, himage_zero, map_zero] at hback_deriv
    exact K.immersion t hback_deriv

/-- A knot is isotopic to its image under the final time-slice of an ambient isotopy.

Source: derived here. -/
theorem ParametrizedKnot.isotopic_ambientImage (K : ParametrizedKnot)
    (Φ : AmbientIsotopy) : K.Isotopic (K.ambientImage Φ 1) := by
  refine ⟨Φ, CircleReparam.id, ?_⟩
  intro t
  change Φ.H 1 (K.curve t) = Φ.H 1 (K.curve t)
  rfl

end MathlibExt.Topology.Knot.Euclidean
