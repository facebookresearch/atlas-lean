/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedPresheafEquivalence

/-! Evaluate restriction and extension on the reduction of the affine dual-number locus. -/

open CategoryTheory Opposite SyntheticDifferentialGeometry.Affine

noncomputable section

universe w

private abbrev D := CommAlgCat.of ℝ (DualNumber ℝ)
private abbrev U : Locusᵒᵖ := op (op D)
private abbrev Dred := (CommAlgCat.reductionReflector ℝ).obj D
private abbrev V : ReducedLocusᵒᵖ := op (op Dred)

-- This presheaf starts on reduced loci: its sections are the lifted elements of their algebras.
private def sections : ReducedPresheaf.{w} where
  obj W := ULift.{w} W.unop.unop.obj
  map f := TypeCat.ofHom fun x ↦ ULift.up (f.unop.unop.hom x.down)

private abbrev E := coreducedPresheafEquivalence.{w}
private abbrev extended := E.inverse.obj sections.{w}

example : ((extendFromReduced.obj sections.{w}).obj U) = sections.{w}.obj V := rfl

example : extendFromReduced.essImage (extended.{w}).obj :=
  (isIso_shapeUnit_iff_mem_essImage _).mp (extended.{w}).property

private abbrev oneClass : Dred.obj :=
  Ideal.Quotient.mk (nilradical D) (1 : DualNumber ℝ)

private abbrev epsilonClass : Dred.obj :=
  Ideal.Quotient.mk (nilradical D) (DualNumber.eps : DualNumber ℝ)

example : (DualNumber.eps : DualNumber ℝ) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

example : epsilonClass = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

example (x : Dred.obj) :
    (((E.unitIso.hom.app extended.{w}).hom.app U) (ULift.up x)).down =
      Ideal.Quotient.mk (nilradical Dred.obj) x := by
  change (CommAlgCat.reductionFunctor ℝ).map ((CommAlgCat.reductionUnit ℝ).app D) x = _
  rw [CommAlgCat.reductionFunctor_map_unit]
  rfl

example : (((E.counitIso.hom.app sections.{w}).app V)
    (ULift.up (Ideal.Quotient.mk (nilradical Dred.obj) oneClass))).down = oneClass := rfl

example : (((E.counitIso.hom.app sections.{w}).app V)
    (ULift.up (Ideal.Quotient.mk (nilradical Dred.obj) epsilonClass))).down = 0 := by
  change epsilonClass = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)

example (x : (extended.{w}).obj.obj U) :
    ((E.unitIso.inv.app extended.{w}).hom.app U)
      (((E.unitIso.hom.app extended.{w}).hom.app U) x) = x :=
  congrArg (fun f : extended.{w} ⟶ extended.{w} ↦ f.hom.app U x)
    (E.unitIso.hom_inv_id_app extended.{w})

example (x : sections.{w}.obj V) :
    ((E.counitIso.hom.app sections.{w}).app V)
      (((E.counitIso.inv.app sections.{w}).app V) x) = x :=
  congrArg (fun f : sections.{w} ⟶ sections.{w} ↦ f.app V x)
    (E.counitIso.inv_hom_id_app sections.{w})

example (x : ((E.functor ⋙ E.inverse).obj extended.{w}).obj.obj U) :
    ((E.unitIso.hom.app extended.{w}).hom.app U)
      (((E.unitIso.inv.app extended.{w}).hom.app U) x) = x :=
  congrArg (fun f : (E.functor ⋙ E.inverse).obj extended.{w} ⟶ _ ↦ f.hom.app U x)
    (E.unitIso.inv_hom_id_app extended.{w})

example (x : ((E.inverse ⋙ E.functor).obj sections.{w}).obj V) :
    ((E.counitIso.inv.app sections.{w}).app V)
      (((E.counitIso.hom.app sections.{w}).app V) x) = x :=
  congrArg (fun f : (E.inverse ⋙ E.functor).obj sections.{w} ⟶ _ ↦ f.app V x)
    (E.counitIso.hom_inv_id_app sections.{w})

example : E.functor.map (E.unitIso.hom.app extended.{w}) ≫
    E.counitIso.hom.app (E.functor.obj extended.{w}) = 𝟙 _ :=
  E.functor_unitIso_comp extended.{w}

example : E.unitIso.hom.app extended.{w} ≫ E.inverse.map (E.counitIso.hom.app sections.{w}) =
    𝟙 extended.{w} :=
  E.unit_inverse_comp sections.{w}

#print axioms SyntheticDifferentialGeometry.Affine.isIso_shapeUnit_iff_mem_essImage
#print axioms SyntheticDifferentialGeometry.Affine.coreducedPresheafEquivalence
