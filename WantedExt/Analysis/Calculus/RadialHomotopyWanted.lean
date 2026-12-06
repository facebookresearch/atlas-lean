/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Topology.Algebra.MulAction

@[expose] public noncomputable section

namespace WantedExt.Analysis.Calculus.RadialHomotopyWanted

open TopologicalSpace Set
open scoped Manifold
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms

/-!
# Radial homotopy on a star-shaped open set

For an open set `U ⊆ ℝᵐ` star-shaped about `a ∈ U`, integration along the radial
segments `t ↦ a + t • (x - a)` defines a homotopy operator `K` on smooth forms with
`d (K ω) + K (d ω) = ω`, hence a primitive for every closed form on `U`.
In degree zero the formula reads `K (df) x = f x - f a`.
-/

/-- An open set `U ⊆ ℝᵐ` is star-shaped about `a` if `a ∈ U` and the segment from `a`
to every point of `U` lies in `U`. -/
def IsStarShaped {m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) : Prop :=
  a ∈ U ∧ ∀ x : EuclideanSpace ℝ (Fin m),
    x ∈ U → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → a + t • (x - a) ∈ U

/-- The radial segment from `a` through `x`, evaluated at time `t`. -/
def seg {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  a + t • (x - a)

theorem continuous_seg {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) :
    Continuous (seg a x) := by
  unfold seg
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem seg_mem {m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (hU : IsStarShaped U a) (x : ↥U) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : seg a x.val t ∈ U :=
  hU.2 x.val x.property t ht0 ht1

/-- On the model space the chart domain over `U` is `U` itself. -/
theorem chartDomain_model_space {m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) :
    chartDomain ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U a = ↑U := by
  unfold chartDomain
  rw [extChartAt_model_space_eq_id]
  simp

/-- Evaluation of a continuous multilinear map at a fixed tuple,
as a continuous linear map. -/
def evalCLM {m p : ℕ} (w : Fin p → EuclideanSpace ℝ (Fin m)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin m)) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M w
      map_add' := fun M N ↦ add_apply M N w
      map_smul' := fun c M ↦ rfl }
    (∏ i, ‖w i‖)
    (fun M ↦ by rw [mul_comm]; exact M.le_opNorm w)

theorem evalCLM_apply {m p : ℕ} (w : Fin p → EuclideanSpace ℝ (Fin m))
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin m)) ℝ) :
    evalCLM w M = M w :=
  rfl

/-- The fibre integrand of the radial homotopy is interval integrable. -/
theorem intervalIntegrable_radial {m k : ℕ} {U : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (hU : IsStarShaped U a)
    (α : ↥(smoothForms ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U (k + 1)))
    (x : ↥U) :
    IntervalIntegrable
      (fun t : ℝ ↦ (t ^ k) •
        (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α.val a
          (seg a x.val t)).toContinuousMultilinearMap)
      MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  have hCF : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α.val a z)
      ↑U := by
    have h := (α.property a).continuousOn
    rw [chartDomain_model_space] at h
    exact h
  have hseg : ContinuousOn (fun t : ℝ ↦ seg a x.val t) (Icc (0 : ℝ) 1) :=
    (continuous_seg a x.val).continuousOn
  have hcomp : ContinuousOn
      (fun t : ℝ ↦ chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        α.val a (seg a x.val t))
      (Icc (0 : ℝ) 1) := by
    apply hCF.comp hseg
    intro t ht
    obtain ⟨ht0, ht1⟩ := mem_Icc.mp ht
    exact seg_mem hU x ht0 ht1
  have hml : ContinuousOn
      (fun t : ℝ ↦ (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        α.val a (seg a x.val t)).toContinuousMultilinearMap)
      (Icc (0 : ℝ) 1) :=
    ContinuousAlternatingMap.toContinuousMultilinearMapLI.continuous.comp_continuousOn hcomp
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ k) (Icc (0 : ℝ) 1) :=
    (continuous_pow k).continuousOn
  exact hpow.smul hml

/-- On the model space, the chart form at any centre evaluates a smooth form directly. -/
theorem chartForm_model_space_apply {m p : ℕ} (U : Opens (EuclideanSpace ℝ (Fin m)))
    (ω : RoughForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U p)
    (a z : EuclideanSpace ℝ (Fin m)) (hz : z ∈ (U : Set (EuclideanSpace ℝ (Fin m))))
    (w : Fin p → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) z) :
    chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) ω a z w =
      ω ⟨z, hz⟩ w := by
  have hdom : z ∈ chartDomain ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U a ↔
      z ∈ (U : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [chartDomain_model_space]
  have hmem : z ∈ chartDomain ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U a :=
    hdom.mpr hz
  have hsymm : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) a).symm z = z := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have hsymmfun : ⇑((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) a).symm) = id := by
    rw [extChartAt_model_space_eq_id]
    rfl
  have hpt : ∀ h : (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) a).symm z ∈
      (U : Set (EuclideanSpace ℝ (Fin m))),
      (⟨(extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) a).symm z, h⟩ : ↥U) = ⟨z, hz⟩ :=
    fun h ↦ Subtype.ext hsymm
  have key : ∀ y : ↥U, ∀ u : Fin p → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y.val,
      (ω y).compContinuousLinearMap
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y.val)) u =
        (ω y) u := by
    intro y u
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp
  unfold chartForm
  rw [dite_eq_left hmem, hpt, hsymmfun, mfderiv_id]
  exact key ⟨z, hz⟩ w

/-- The radial homotopy operator: for a smooth `(k+1)`-form `ω` on a set star-shaped
about `a`, `(K ω) x` is the fibre integral of `ω` along the radial segment, with the
radial direction inserted in the first slot:
`(K ω) x v = ∫ t in 0..1, t ^ k * ω (seg a x t) (radial direction, v)`.
See `radialHomotopy_apply` for the exact pointwise formula. -/
noncomputable def radialHomotopy {m k : ℕ} {U : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (hU : IsStarShaped U a)
    (α : ↥(smoothForms ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U (k + 1))) :
    RoughForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U k :=
  fun x ↦ ContinuousAlternatingMap.mk
    ((∫ t in (0 : ℝ)..1, (t ^ k) •
      (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α.val a
        (seg a x.val t)).toContinuousMultilinearMap).curryLeft (x.val - a))
    (fun v i j hij hne ↦ by
      have hijE : (fun i ↦ (v i : EuclideanSpace ℝ (Fin m))) i =
          (fun i ↦ (v i : EuclideanSpace ℝ (Fin m))) j := hij
      set w : Fin (k + 1) → EuclideanSpace ℝ (Fin m) :=
        Fin.cons (α := fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin m))
          (x.val - a) (fun i ↦ (v i : EuclideanSpace ℝ (Fin m))) with hw
      have hInt := intervalIntegrable_radial hU α x
      have hcomm := (evalCLM w).intervalIntegral_comp_comm hInt
      have h0 : ∀ t : ℝ, (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
          α.val a (seg a x.val t)) w = 0 := by
        intro t
        exact (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
          α.val a (seg a x.val t)).toAlternatingMap.map_eq_zero_of_eq' _ _ _
          (by simp only [hw]; exact hijE)
          (fun h ↦ hne (Fin.succ_inj.mp h))
      have hfun : (fun t : ℝ ↦ evalCLM w ((t ^ k) •
          (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
            α.val a (seg a x.val t)).toContinuousMultilinearMap)) = 0 := by
        funext t
        change (t ^ k) • (((chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
          α.val a (seg a x.val t)).toContinuousMultilinearMap) w) = 0
        have h0' : ((chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
            α.val a (seg a x.val t)).toContinuousMultilinearMap) w = 0 :=
          h0 t
        rw [h0', smul_zero]
      have hzero : (∫ t in (0 : ℝ)..1, evalCLM w ((t ^ k) •
          (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
            α.val a (seg a x.val t)).toContinuousMultilinearMap)) = 0 := by
        rw [hfun]
        exact intervalIntegral.integral_zero
      rw [hzero] at hcomm
      exact hcomm.symm)

/-- The pointwise formula for the radial homotopy operator. On the model space the
chart form is the form itself (`chartForm_model_space_apply`), so this is the classical
fibre integral `(K ω) x v = ∫ t in 0..1, t ^ k * ω (seg a x t) (x - a, v)`. -/
theorem radialHomotopy_apply {m k : ℕ} {U : Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m)} (hU : IsStarShaped U a)
    (α : ↥(smoothForms ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U (k + 1)))
    (x : ↥U) (v : Fin k → EuclideanSpace ℝ (Fin m)) :
    radialHomotopy hU α x v = ∫ t in (0 : ℝ)..1, (t ^ k) *
      (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        α.val a (seg a x.val t)) (Fin.cons (x.val - a) v) := by
  have hInt := intervalIntegrable_radial hU α x
  have hcomm := (evalCLM (Fin.cons (x.val - a) v)).intervalIntegral_comp_comm hInt
  change evalCLM (Fin.cons (x.val - a) v) (∫ t in (0 : ℝ)..1, (t ^ k) •
      (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α.val a
        (seg a x.val t)).toContinuousMultilinearMap)
    = ∫ t in (0 : ℝ)..1, (t ^ k) *
      (chartForm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        α.val a (seg a x.val t)) (Fin.cons (x.val - a) v)
  rw [← hcomm]
  apply intervalIntegral.integral_congr
  intro t _
  rfl

/-- **Radial homotopy formula on a star-shaped open set.** Let `U ⊆ ℝᵐ` be open and
star-shaped about `a ∈ U`. For a smooth `(k+1)`-form `ω` on `U`, the radial homotopy
`K ω` is smooth and `d (K ω) + K (d ω) = ω` on `U`; in particular a closed form has the
single primitive `K ω` on `U` (if `d ω = 0` then `d (K ω) = ω`). In degree zero,
`K (df) x = f x - f a`.

The hypotheses `hdω` and `hdφ` (the exterior derivative of a smooth form on `U` is
smooth) are the standard background fact used to form `K (d ω)`; cf. `ExteriorTheory`
for global forms.

Sources: R. Sjamaar, *Manifolds and Differential Forms*, revised edition (2017),
Theorem 10.17 and Example 10.18; L. Sadun, *Notes on Differential Forms*,
arXiv:1604.07862v1, ch. 5, §3. -/
public theorem_wanted radialHomotopy_identity (m k : ℕ) (U : Opens (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m)) (hU : IsStarShaped U a)
    (α : ↥(smoothForms ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U (k + 1)))
    (hdω : IsSmooth ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      (exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α.val))
    (φ : ↥(smoothForms ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) U 0))
    (hdφ : IsSmooth ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      (exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) φ.val)) :
    IsSmooth ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) (radialHomotopy hU α) ∧
    exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        (radialHomotopy hU α) +
      radialHomotopy hU ⟨exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin m)) α.val, hdω⟩ = α.val ∧
    (∀ x : ↥U, (radialHomotopy hU ⟨exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin m)) φ.val, hdφ⟩ x) 0
      = (φ.val x) 0 - (φ.val ⟨a, hU.1⟩) 0) ∧
    (exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α.val = 0 →
      exteriorDerivative ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        (radialHomotopy hU α) = α.val)

end WantedExt.Analysis.Calculus.RadialHomotopyWanted
