/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.EvaluationSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Evaluation of maps out of the circle

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Exercise 6, p. 38 and Lemma 1.19, p. 37.
-/

public noncomputable section

open Topology Set ContinuousMap FundamentalGroup
open scoped unitInterval

namespace FreeLoop

variable {X : Type*} [TopologicalSpace X]

private def param : C(I, UnitAddCircle) :=
  ⟨fun t => (t.val : UnitAddCircle), (AddCircle.continuous_mk' _).comp continuous_subtype_val⟩

private lemma onto : Function.Surjective param := by
  intro z
  obtain ⟨r, hr, eq⟩ := (AddCircle.coe_image_Icc_eq (1 : ℝ) 0).symm ▸ mem_univ z
  exact ⟨⟨r, by simpa using hr⟩, eq⟩

private abbrev intervalPath (f : Space X) : Path (f.val 0) (f.val 0) :=
  ⟨f.val, rfl, f.property.symm⟩

private def descend (l : Space X) : C(UnitAddCircle, X) where
  toFun := AddCircle.liftIco 1 0 (intervalPath l).extend
  continuous_toFun := AddCircle.liftIco_zero_continuous (by simp)
    (intervalPath l).continuous_extend.continuousOn

private lemma descend_param (l : Space X) (t : I) : descend l (param t) = l.val t := by
  by_cases h : (t : ℝ) = 1
  · have eq : t = 1 := Subtype.ext h; subst t
    change AddCircle.liftIco (1 : ℝ) 0 (intervalPath l).extend ((1 : ℝ) : UnitAddCircle) = l.val 1
    rw [AddCircle.coe_period, ← AddCircle.coe_zero, AddCircle.liftIco_zero_coe_apply (by norm_num)]
    exact (intervalPath l).extend_zero.trans l.property
  · rw [show descend l (param t) = AddCircle.liftIco 1 0 (intervalPath l).extend
        ((t : ℝ) : UnitAddCircle) from rfl, AddCircle.liftIco_zero_coe_apply ⟨t.property.1,
          lt_of_le_of_ne t.property.2 h⟩]; exact (intervalPath l).extend_extends' t

/-- **Circle maps are homeomorphic to the free loop space of interval maps.**
Precomposition by the period-one parametrization of the additive circle identifies its
compact-open mapping space with the compact-open interval maps having equal endpoints.
No separation hypothesis is imposed on the value space.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 6, p. 38, for conjugacy and free homotopy of circle maps. The
compact-open homeomorphism between the two models is derived here. -/
def circleHomeomorph (X : Type*) [TopologicalSpace X] : C(UnitAddCircle, X) ≃ₜ Space X where
  toFun f := ⟨f.comp param, congrArg f (show param 0 = param 1 from (AddCircle.coe_period 1).symm)⟩
  invFun := descend
  left_inv f := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := onto z; exact descend_param _ t
  right_inv l := Subtype.ext (ContinuousMap.ext (descend_param l))
  continuous_toFun := (continuous_precomp param).subtype_mk _
  continuous_invFun := by
    apply continuous_compactOpen.mpr; intro K hK U hU
    have hc : IsCompact (param ⁻¹' K) := (hK.isClosed.preimage param.continuous).isCompact
    have eq : {l : Space X | MapsTo (descend l) K U} =
        Subtype.val ⁻¹' {f : C(I, X) | MapsTo f (param ⁻¹' K) U} := by
      ext l; constructor
      · intro h t ht; exact descend_param l t ▸ h ht
      · intro h z hz; obtain ⟨t, rfl⟩ := onto z; rw [descend_param]; exact h hz
    rw [eq]; exact (isOpen_setOfPred_mapsTo hc hU).preimage continuous_subtype_val

@[simp] theorem circleHomeomorph_apply (f : C(UnitAddCircle, X)) (t : I) :
    (circleHomeomorph X f).val t = f ((t : ℝ) : UnitAddCircle) := by rfl

-- One positive turn with its basepoint literally at the value of the circle map at zero.
abbrev turn (f : C(UnitAddCircle, X)) : Path (f 0) (f 0) :=
  ⟨f.comp ⟨fun t : I => ((t : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' _).comp continuous_subtype_val⟩,
    rfl, congrArg f (AddCircle.coe_period 1)⟩

/-- **Evaluation on circle maps has image the centralizer of the parametrized loop.**
For a map from the circle to an arbitrary space, evaluating at zero sends its mapping
space fundamental group onto exactly the classes commuting with one turn around that
map. The centralizer is taken at the value of the map at zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Lemma 1.19, p. 37, for basepoint transport. The free
homotopy classification is posed as an exercise in §1.1, Exercise 6, p. 38. The exact
image of evaluation at an individual circle map is derived here. -/
theorem circle_subgroup (f : C(UnitAddCircle, X)) :
    Evaluation.subgroup f 0 = Subgroup.centralizer
      {fromPath (Path.Homotopic.Quotient.mk (turn f))} := by
  let e := circleHomeomorph X
  let a := turn f
  have h := evaluation_range a
  rw [← h]; ext v; constructor
  · rintro ⟨u, rfl⟩
    let p := loopRepresentative u
    let r : Path (ofPath a) (ofPath a) := (p.map e.continuous).cast rfl rfl
    refine ⟨fromPath (Path.Homotopic.Quotient.mk r), ?_⟩
    let ε : C(C(UnitAddCircle, X), X) := ⟨fun g => g 0, continuous_eval_const _⟩
    refine Eq.trans ?_ (congrArg (map ε f) (fromPath_loopRepresentative u))
    rw [mapOfEq_apply]; apply CategoryTheory.End.ext; rfl
  · rintro ⟨u, rfl⟩
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
    let q : Path f f := (p.map e.symm.continuous).cast (e.symm_apply_apply f).symm
      (e.symm_apply_apply f).symm
    refine ⟨fromPath (Path.Homotopic.Quotient.mk q), ?_⟩
    apply CategoryTheory.End.ext; rw [mapOfEq_apply]; change _ = (u.toPath.map _).cast _ _
    rw [← hp, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    apply congrArg Path.Homotopic.Quotient.mk; ext t
    exact congrArg (fun l : Space X => l.val 0) (e.apply_symm_apply (p t))

end FreeLoop
