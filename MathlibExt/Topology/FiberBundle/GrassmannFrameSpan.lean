/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.Instances.Grassmannian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # The span of a real orthonormal frame in graph coordinates -/
noncomputable section
open Set Function Module Topology RealGrassmannian
open scoped Matrix

namespace GrassmannFrame
variable {k n : ℕ}
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" k:arg n:arg => {v : Fin k → E n // Orthonormal ℝ v}
local notation "R" n:arg => Fin n → ℝ
local notation "Split" => (R n) ≃ₗ[ℝ] (R k) × (R (n - k))

public def columns (v : V k n) : Matrix (Fin n) (Fin k) ℝ := fun a i ↦ v.val i a

public theorem columns_apply (v : V k n) (a i) : columns v a i = v.val i a := by rfl

public theorem continuous_columns : Continuous (columns (k := k) (n := n)) := by
  apply continuous_pi; intro a; apply continuous_pi; intro i
  exact (PiLp.continuous_apply 2 _ a).comp ((continuous_apply i).comp continuous_subtype_val)

public theorem gram_one (v : V k n) : (columns v)ᵀ * columns v = 1 := by
  ext i j; simpa [Matrix.mul_apply, columns, Matrix.one_apply, PiLp.inner_apply,
    Real.inner_apply, mul_comm] using (orthonormal_iff_ite.mp v.property i j)

private def synth (v : V k n) : (R k) →L[ℝ] (R n) := (columns v).mulVecLin.toContinuousLinearMap

private lemma inject (v : V k n) : Injective (synth v) := by
  intro x y eq; have h := congrArg ((columns v)ᵀ.mulVec) eq
  change (columns v)ᵀ *ᵥ (columns v *ᵥ x) = (columns v)ᵀ *ᵥ (columns v *ᵥ y) at h
  simpa only [Matrix.mulVec_mulVec, gram_one, Matrix.one_mulVec] using h

public def plane (v : V k n) : RealGrassmannian k n :=
  ⟨(columns v).mulVecLin.range, by
    have inj : Injective (columns v).mulVecLin := inject v
    rw [LinearMap.finrank_range_of_inj inj, finrank_fin_fun]⟩

public theorem plane_span (v : V k n) : (plane v : Submodule ℝ (R n)) = Submodule.span ℝ (range
    (columns v).col) := Matrix.range_mulVecLin _

private lemma csynth : Continuous (synth (k := k) (n := n)) := by
  apply continuous_iff_continuousAt.mpr; intro v; apply continuousAt_clm_apply.mpr; intro x
  apply Continuous.continuousAt; apply continuous_pi; intro j
  change Continuous (fun z : V k n ↦ ∑ i, columns z j i * x i)
  apply continuous_finsetSum; intro i _
  exact ((continuous_apply i).comp
    ((continuous_apply j).comp continuous_columns)).mul continuous_const

private def top (g : Split) : (R n) →L[ℝ] (R k) :=
  (LinearMap.fst ℝ _ _ ∘ₗ g.toLinearMap).toContinuousLinearMap

private def bot (g : Split) : (R n) →L[ℝ] (R (n - k)) :=
  (LinearMap.snd ℝ _ _ ∘ₗ g.toLinearMap).toContinuousLinearMap

private def denom (g : Split) (v : V k n) := (top g).comp (synth v)

private def numer (g : Split) (v : V k n) := (bot g).comp (synth v)

private lemma unit_at (g : Split) (v : V k n) (h : plane v ∈ chartSource g) : IsUnit
    (denom g v) := by
  have inj : Injective (denom g v) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    apply (inject v); rw [map_zero]; exact h (synth v x) ⟨x, rfl⟩ hx
  let e := (LinearEquiv.ofInjectiveEndo (denom g v).toLinearMap inj).toContinuousLinearEquiv
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm e, rfl⟩

private lemma local_eq (g : Split) (v : V k n) (h : IsUnit (denom g v)) :
    plane v = graphSubmodule g ((numer g v).comp (Ring.inverse (denom g v))) := by
  obtain ⟨u, hu⟩ := h
  apply RealGrassmannian.ext; apply Submodule.eq_of_le_of_finrank_eq _ (by simp); rintro _ ⟨x, rfl⟩
  apply mem_graphSubmodule.mpr
  change numer g v x = numer g v (Ring.inverse (denom g v) (denom g v x)); congr 1
  rw [← hu, Ring.inverse_unit, ← mul_apply_eq_comp, u.inv_mul, one_apply_eq_self]

/-- **Taking the span of a frame is continuous in the Grassmann graph charts.**
The map from ordered real orthonormal $k$-frames in Euclidean $n$-space to their
$k$-planes is continuous for the ordinary subspace topology on frames and the existing
graph-chart topology on the real Grassmannian.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem continuous_plane : Continuous (plane (k := k) (n := n)) := by
  apply continuous_iff_continuousAt.mpr; intro v
  let g := chartIso (plane v)
  have hd : Continuous (denom g) := continuous_const.clm_comp csynth
  have hn : Continuous (numer g) := continuous_const.clm_comp csynth
  have hu := unit_at g v (mem_chartSource_chartIso _)
  have c : Continuous (graphSubmodule g) := by
    have h := (graphChartHomeomorph g).continuousOn_invFun
    change ContinuousOn (graphSubmodule g) univ at h; exact continuousOn_univ.mp h
  obtain ⟨u, eu⟩ := hu
  have ci := (contDiffAt_ringInverse ℝ (n := 0) u).continuousAt
  rw [eu] at ci
  have ca := c.continuousAt.comp (hn.continuousAt.clm_comp (ci.comp hd.continuousAt))
  apply ca.congr_of_eventuallyEq
  have op : IsOpen {a : (R k) →L[ℝ] (R k) | IsUnit a} := Units.isOpen
  filter_upwards [hd.continuousAt (op.mem_nhds (show IsUnit (denom g v) from ⟨u, eu⟩))] with w hw
  exact local_eq g w hw

end GrassmannFrame
end
