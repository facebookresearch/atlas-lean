/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.MappingLogSheets
import Mathlib.Tactic

/-! # Normalized logarithm coordinates for a connected source -/
noncomputable section
open Set Function Topology ContinuousMap
namespace MappingLog
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (f : C(X, UnitAddCircle)) (x₀ : X)
local notation "RealBased" T:arg x:arg => {u : C(T, ℝ) // u x = 0}

private def center : C(C(X, ℝ), RealBased X x₀) :=
  ⟨fun u ↦ ⟨u - ContinuousMap.const X (u x₀), sub_self _⟩,
    (continuous_id.sub (continuous_const'.comp (continuous_eval_const x₀))).subtype_mk _⟩

variable [PreconnectedSpace X]
omit [CompactSpace X] [T2Space X] in
private lemma sheet_const (v : (period X).ker) (x : X) : v.val x = v.val x₀ := by
  rw [← sheet_read, ← sheet_read X v x₀]
  exact congrArg (fun k : ℤ ↦ (k : ℝ))
    (((sheet X).symm v).continuous.isConst_of_preconnectedSpace x x₀)

private lemma agrees : FactorsThrough (center x₀) (project X f) := by
  intro a b eq
  have h := congrArg Subtype.val eq; rw [project_apply, project_apply, add_left_inj] at h
  let v : (period X).ker := ⟨a - b, by change period X (a - b) = 0; rw [map_sub, h, sub_self]⟩
  apply Subtype.ext; ext x; change a x - a x₀ = b x - b x₀
  have e : a x - b x = a x₀ - b x₀ := sheet_const x₀ v x; linarith

private def projMap : C(C(X, ℝ), pathComponent f) := ⟨project X f, (project_cover X f).continuous⟩

-- Normalization removes the constant sheet discrepancy before quotient descent.
private def residual : C(pathComponent f, RealBased X x₀) :=
  (show IsQuotientMap (projMap f) from (project_cover X f).toIsQuotientMap).lift (center x₀)
    (agrees f x₀)

private lemma residual_proj (u : C(X, ℝ)) : residual f x₀ (project X f u) = center x₀ u :=
  let q : IsQuotientMap (projMap f) := (project_cover X f).toIsQuotientMap
  DFunLike.congr_fun (q.lift_comp (center x₀) (agrees f x₀)) u

private def rebuild (q : UnitAddCircle × RealBased X x₀) : pathComponent f :=
  let c : ℝ := AddCircle.equivIco (1 : ℝ) 0 (q.1 - f x₀)
  project X f (q.2.val + ContinuousMap.const X c)

omit [PreconnectedSpace X] in
private lemma rebuild_read (q : UnitAddCircle × RealBased X x₀) (x : X) :
    (rebuild f x₀ q).val x = (q.2.val x : UnitAddCircle) + (q.1 - f x₀) + f x := by
  simp only [rebuild, project_apply, ContinuousMap.add_apply, period_apply,
    ContinuousMap.const_apply,
    AddCircle.coe_add, AddCircle.coe_equivIco]

/-- **A product chart for a connected-source circle mapping component.**
Fix a point of a connected compact Hausdorff source. The path component of any
circle-valued map is homeomorphic to the circle times the space of continuous real
functions vanishing at the fixed source point, with their compact-open subspace topology.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def coordinates : pathComponent f ≃ₜ UnitAddCircle × RealBased X x₀ := by
  let fw (g : pathComponent f) := (g.val x₀, residual f x₀ g)
  refine { toFun := fw, invFun := rebuild f x₀, left_inv := ?_, right_inv := ?_,
           continuous_toFun := ((continuous_eval_const x₀).comp continuous_subtype_val).prodMk
             (residual f x₀).continuous, continuous_invFun := ?_ }
  · intro g; obtain ⟨u, rfl⟩ := (project_cover X f).surjective g
    apply Subtype.ext; ext x
    rw [rebuild_read]; simp only [fw, residual_proj, project_apply, ContinuousMap.add_apply,
      period_apply]; change ((u x - u x₀ : ℝ) : UnitAddCircle) + (_ - _) + _ = _
    rw [AddCircle.coe_sub]; abel
  · intro q; apply Prod.ext
    · change (rebuild f x₀ q).val x₀ = q.1; rw [rebuild_read, q.2.property]; simp
    · change residual f x₀ (project X f _) = q.2; rw [residual_proj]; apply Subtype.ext; ext x
      change q.2.val x + _ - (q.2.val x₀ + _) = q.2.val x
      simp only [ContinuousMap.const_apply, q.2.property, zero_add, add_sub_cancel_right]
  · apply Continuous.subtype_mk
    have h : Continuous (fun q : UnitAddCircle × RealBased X x₀ ↦
        period X q.2.val + ContinuousMap.const X (q.1 - f x₀)) :=
      ((continuous_period X).comp (continuous_subtype_val.comp continuous_snd)).add
        (continuous_const'.comp (continuous_fst.sub (continuous_const (y := f x₀))))
    exact (h.add (continuous_const (y := f))).congr fun q ↦
      ContinuousMap.ext fun x ↦ by
        change period X q.2.val x + (q.1 - f x₀) + f x = (rebuild f x₀ q).val x
        rw [period_apply, rebuild_read]

public theorem coordinates_fst (g : pathComponent f) : (coordinates f x₀ g).1 = g.val x₀ := by rfl

public theorem coordinates_log (u : C(X, ℝ)) (x : X) :
    (coordinates f x₀ (project X f u)).2.val x = u x - u x₀ := by
  change (residual f x₀ (project X f u)).val x = _; rw [residual_proj]; rfl

public theorem coordinates_restore (q : UnitAddCircle × RealBased X x₀) (x : X) :
    ((coordinates f x₀).symm q).val x = (q.2.val x : UnitAddCircle) + (q.1 - f x₀) + f x :=
  rebuild_read f x₀ q x

end MappingLog
end
