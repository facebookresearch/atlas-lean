/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.MappingLocalLogarithm
import Mathlib.Tactic

/-! # Integer sheets of the pointwise logarithm covering -/
noncomputable section
open Set Function Topology ContinuousMap
namespace MappingLog
variable (X : Type*) [TopologicalSpace X]

private def integerHom : C(X, ℤ) →+ (period X).ker where
  toFun k := ⟨⟨fun x ↦ (k x : ℝ), Real.isometry_intCast.continuous.comp k.continuous⟩, by
    apply DFunLike.ext; intro x; rw [period_apply]; apply (AddCircle.coe_eq_zero_iff ..).mpr
    exact ⟨k x, by simp⟩⟩
  map_zero' := by apply Subtype.ext; ext x; exact Int.cast_zero
  map_add' a b := by apply Subtype.ext; ext x; exact Int.cast_add ..

public def sheet : C(X, ℤ) ≃+ (period X).ker := by
  apply AddEquiv.ofBijective (integerHom X); constructor
  · intro k l h; ext x
    exact Int.cast_injective (α := ℝ) (congrArg (fun v : (period X).ker ↦ v.val x) h)
  · intro v
    have e (x : X) : ∃ n : ℤ, (n : ℝ) = v.val x := by
      have h := DFunLike.congr_fun (show period X v.val = 0 from v.property) x
      rw [period_apply] at h
      simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff ..).mp h
    choose k hk using e
    have c : Continuous k := Real.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr
      (v.val.continuous.congr fun x ↦ (hk x).symm)
    exact ⟨⟨k, c⟩, Subtype.ext (ContinuousMap.ext hk)⟩

public theorem sheet_apply (k : C(X, ℤ)) (x : X) : (sheet X k).val x = (k x : ℝ) := by rfl

public theorem sheet_read (v : (period X).ker) (x : X) :
    ((sheet X).symm v x : ℝ) = v.val x := by
  rw [← sheet_apply, (sheet X).apply_symm_apply]

/-- **The difference between two real lifts is an integer-valued function.**
Two continuous real functions have the same reduction modulo one if and only if there
is a unique continuous integer-valued function which, added to the first, gives the second.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem same_projection (u v : C(X, ℝ)) : period X u = period X v ↔
    ∃! k : C(X, ℤ), ∀ x, v x = u x + (k x : ℝ) := by
  constructor
  · intro h
    let d : (period X).ker := ⟨v - u, by change period X (v - u) = 0; rw [map_sub, h, sub_self]⟩
    refine ⟨(sheet X).symm d, fun x ↦ ?_, fun k hk ↦ ?_⟩
    · rw [sheet_read]; change v x = u x + (v x - u x); abel
    · ext x; apply Int.cast_injective (α := ℝ); rw [sheet_read]
      change (k x : ℝ) = v x - u x; rw [hk x]; abel
  · rintro ⟨k, hk, _⟩
    have h : v = u + (sheet X k).val := ContinuousMap.ext fun x ↦ by simpa [sheet_apply] using hk x
    rw [h, map_add, show period X (sheet X k).val = 0 from (sheet X k).property, add_zero]

public theorem kernel_discrete [CompactSpace X] : IsDiscrete ((period X).ker : Set C(X, ℝ)) := by
  apply isDiscrete_iff_discreteTopology.mpr; apply discreteTopology_iff_isOpen_singleton_zero.mpr
  let U : Set C(X, ℝ) := {u | MapsTo u univ (Ioo (-1) 1)}
  have op : IsOpen U := isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioo
  have eq : {(0 : (period X).ker)} = Subtype.val ⁻¹' U := by
    ext v; constructor
    · rintro rfl; intro _ _; exact ⟨by norm_num, by norm_num⟩
    · intro h; apply mem_singleton_iff.mpr; apply Subtype.ext; ext x
      have b : -1 < ((sheet X).symm v x : ℝ) ∧ ((sheet X).symm v x : ℝ) < 1 := by
        rw [sheet_read]; exact h (mem_univ x)
      have zb : -1 < (sheet X).symm v x ∧ (sheet X).symm v x < 1 := by exact_mod_cast b
      have z : (sheet X).symm v x = 0 := by omega
      change v.val x = 0; rw [← sheet_read, z, Int.cast_zero]
  rw [eq]; exact op.preimage continuous_subtype_val

variable [CompactSpace X] [T2Space X]
public theorem range_cover : IsAddQuotientCoveringMap (period X).rangeRestrict (period X).ker := by
  let q := period X
  have op : IsOpenMap q.rangeRestrict := by
    intro U hu
    have eq : q.rangeRestrict '' U = Subtype.val ⁻¹' (q '' U) := by
      ext g; constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, he⟩; exact ⟨v, hv, Subtype.ext he⟩
    rw [eq]; exact (period_open X U hu).preimage continuous_subtype_val
  have qt := op.isQuotientMap ((continuous_period X).subtype_mk _) q.rangeRestrict_surjective
  have e : q.rangeRestrict.ker = q.ker := by ext v; exact Subtype.ext_iff
  exact (IsAddQuotientCoveringMap.addSubgroup_congr q.rangeRestrict C(X, ℝ) _ _ e).mp
    (qt.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (by
      rw [e]; exact kernel_discrete X))

public theorem component_iff (f g : C(X, UnitAddCircle)) :
    g ∈ pathComponent f ↔ g - f ∈ (period X).range := by
  rw [← SetLike.mem_coe, liftable_component]; change Joined f g ↔ Joined 0 (g - f)
  constructor
  · intro h; simpa using h.map (continuous_id.sub continuous_const : Continuous (fun z ↦ z - f))
  · intro h; simpa using h.map (continuous_id.add continuous_const : Continuous (fun z ↦ z + f))

/-- **Path components of compact-source circle mapping spaces are clopen.**
Every path component of the compact-open space of continuous maps from a compact
Hausdorff space to the circle is both open and closed.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem component_clopen (f : C(X, UnitAddCircle)) : IsClopen (pathComponent f) := by
  have eq : pathComponent f = (fun g ↦ g - f) ⁻¹' ((period X).range : Set C(X, UnitAddCircle)) :=
    Set.ext (component_iff X f)
  rw [eq]; exact (liftable_clopen X).preimage (continuous_id.sub continuous_const)

private def shift (f : C(X, UnitAddCircle)) : (period X).range ≃ₜ pathComponent f where
  toFun r := ⟨r.val + f, (component_iff X f _).mpr (by simp)⟩
  invFun g := ⟨g.val - f, (component_iff X f _).mp g.property⟩
  left_inv r := Subtype.ext (add_sub_cancel_right ..)
  right_inv g := Subtype.ext (sub_add_cancel ..)
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _

public def project (f : C(X, UnitAddCircle)) : C(X, ℝ) → pathComponent f :=
  shift X f ∘ (period X).rangeRestrict

public theorem project_apply (f : C(X, UnitAddCircle)) (u : C(X, ℝ)) :
    (project X f u).val = period X u + f := by rfl

public theorem project_zero (f : C(X, UnitAddCircle)) :
    project X f 0 = ⟨f, mem_pathComponent_self f⟩ := by
  apply Subtype.ext; rw [project_apply, map_zero, zero_add]

/-- **A logarithm covering of each component of a circle mapping space.**
For a compact Hausdorff source and a reference circle-valued map, translated pointwise
reduction modulo one gives a quotient covering of its path component by the space of real
functions. The acting group is the kernel of pointwise reduction, acting by translation.

Source: Derived here. Background: A. Hatcher, *Algebraic Topology*, author's online edition,
§1.3, Proposition 1.30, p. 60, and Appendix, Proposition A.14, p. 530
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem project_cover (f : C(X, UnitAddCircle)) :
    IsAddQuotientCoveringMap (project X f) (period X).ker :=
  (range_cover X).homeomorph_comp (shift X f)

end MappingLog
end
