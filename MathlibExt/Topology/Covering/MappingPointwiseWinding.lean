/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.MappingLogSheets
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-! # Pointwise winding of loops of circle-valued functions -/
noncomputable section
open Set Function Topology ContinuousMap unitInterval
namespace MappingLog
variable (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (f : C(X, UnitAddCircle))
local notation "base" g:arg => (Subtype.mk g (mem_pathComponent_self g) : pathComponent g)

private def start : project X f ⁻¹' {base f} := ⟨0, project_zero X f⟩

/-- **The fundamental group of a component of a circle mapping space.**
For any compact Hausdorff source, the fundamental group of the path component based at
a given circle-valued function is isomorphic to the additive group of continuous
integer-valued functions on the source.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def windingEquiv : FundamentalGroup (pathComponent f) (base f) ≃* Multiplicative C(X, ℤ) :=
  ((project_cover X f).fundamentalGroupEquiv (x := base f) (start X f)).trans <|
    MulOpposite.opMulEquiv.symm.trans (sheet X).symm.toMultiplicative

public theorem winding_lift (γ : Path (base f) (base f)) (L : C(I, C(X, ℝ)))
    (hl : project X f ∘ L = γ) (h0 : L 0 = 0) :
    (sheet X ((windingEquiv X f (.of (.mk γ))).toAdd)).val = L 1 := by
  have endpt := (congrFun hl 1).trans γ.target
  have h := congrArg Subtype.val endpt
  change (project X f (L 1)).val = f at h; rw [project_apply] at h
  let deck : (period X).ker := ⟨L 1, (add_left_inj f).mp (h.trans (zero_add f).symm)⟩
  -- The additive monodromy sends the loop to the forward endpoint of its zero-start lift.
  have read : (project_cover X f).fundamentalGroupEquiv (x := base f) (start X f) (.of (.mk γ)) =
      MulOpposite.op (Multiplicative.ofAdd deck) :=
    (project_cover X f).fundamentalGroupToMulOpposite_apply_mk_eq hl h0 (by
      change L 1 = deck.val + 0; rw [add_zero])
  simp only [windingEquiv, MulEquiv.trans_apply, read]
  change (sheet X ((sheet X).symm deck)).val = L 1; rw [(sheet X).apply_symm_apply]

/-- **Evaluation reads the winding of a loop of circle-valued functions.**
At each source point the integer assigned to a loop in the mapping-space component is
the ordinary winding number of the loop obtained by evaluation there.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem winding_eval (γ : Path (base f) (base f)) (x : X) :
    ((windingEquiv X f (.of (.mk γ))).toAdd) x = AddCircle.windingNumber (.of (.mk
      (γ.map ((continuous_eval_const x).comp continuous_subtype_val)))) := by
  let cov := (project_cover X f).isCoveringMap
  have hs : γ 0 = project X f 0 := γ.source.trans (project_zero X f).symm
  let L := cov.liftPath γ.toContinuousMap 0 hs
  have hl : project X f ∘ L = γ := cov.liftPath_lifts γ.toContinuousMap 0 hs
  have h0 : L 0 = 0 := cov.liftPath_zero γ.toContinuousMap 0 hs
  let c : ℝ := AddCircle.equivIco (1 : ℝ) 0 (f x)
  have hc : (c : UnitAddCircle) = f x := AddCircle.coe_equivIco
  -- A constant real representative of the base value shifts the evaluated lift.
  let l : C(I, ℝ) := ⟨fun t ↦ L t x + c,
    ((continuous_eval_const x).comp L.continuous).add continuous_const⟩
  have lift : ((↑) : ℝ → UnitAddCircle) ∘ l =
      γ.map ((continuous_eval_const x).comp continuous_subtype_val) := by
    funext t; change ((L t x + c : ℝ) : UnitAddCircle) = (γ t).val x
    rw [AddCircle.coe_add, hc, ← period_apply]; have e := congrArg Subtype.val (congrFun hl t)
    change (project X f (L t)).val = _ at e; rw [project_apply] at e; exact DFunLike.congr_fun e x
  apply Int.cast_injective (α := ℝ); rw [AddCircle.windingNumber_eq_div _ l lift, div_one]
  change _ = (L 1 x + c) - (L 0 x + c); rw [h0]
  simp only [ContinuousMap.zero_apply, zero_add, add_sub_cancel_right]
  rw [← sheet_apply, winding_lift X f γ L hl h0]

public def turn (k : C(X, ℤ)) : Path (base f) (base f) where
  toFun t := project X f ((t : ℝ) • (sheet X k).val)
  continuous_toFun :=
    (project_cover X f).continuous.comp (continuous_subtype_val.smul continuous_const)
  source' := by simp [project_zero]
  target' := by
    apply Subtype.ext; rw [project_apply, show ((1 : I) : ℝ) = 1 from rfl, one_smul]
    rw [show period X (sheet X k).val = 0 from (sheet X k).property, zero_add]

public theorem turn_apply (k : C(X, ℤ)) (t : I) (x : X) :
    (turn X f k t).val x = (((t : ℝ) * (k x : ℝ) : ℝ) : UnitAddCircle) + f x := by
  change (project X f ((t : ℝ) • (sheet X k).val)).val x = _
  rw [project_apply]; simp [period_apply, sheet_apply, smul_eq_mul]

/-- **Turning pointwise realizes the prescribed integer winding function.**
For a compact Hausdorff source, the loop that turns a chosen circle-valued map by a
continuous function of integer speeds has that function as its winding class.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem winding_turn (k : C(X, ℤ)) :
    (windingEquiv X f (.of (.mk (turn X f k)))).toAdd = k := by
  apply (sheet X).injective; apply Subtype.ext
  let L : C(I, C(X, ℝ)) := ⟨fun t ↦ (t : ℝ) • (sheet X k).val,
    continuous_subtype_val.smul continuous_const⟩
  have h0 : L 0 = 0 := by simp [L]
  exact (winding_lift X f _ L rfl h0).trans (by simp [L])

end MappingLog
end
