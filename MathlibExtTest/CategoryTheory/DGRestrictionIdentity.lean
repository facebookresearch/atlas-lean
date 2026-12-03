/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGRestrictionIdentity

namespace MathlibExtTest.CategoryTheory.DGRestrictionIdentity

open _root_.CategoryTheory _root_.Opposite
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBimodulePushforwardModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable {k : Type u} [Field k] (A : DGCat k) (T : EnvelopingMap (𝟙 A))
  (R : RestrictionModel T.functor) (M : RightModule k (enveloping A A)) (x : A) (y : Aᵒᵖ)

example (n : ℤ) :
    (moduleComponent ((dg_restriction_identity k A T R).iso M).hom (moduleIndex A A x y)).f n =
      (restrictionValueIso T R M x y).hom.f n := by
  rw [(dg_restriction_identity k A T R).value_eq M x y]

example : moduleComponent ((dg_restriction_identity k A T R).iso M).inv (moduleIndex A A x y) =
    (restrictionValueIso T R M x y).inv := by
  let I := dg_restriction_identity k A T R
  let ev := moduleEvaluationFunctor (k := k) (moduleIndex A A x y)
  let i := I.iso M
  let j := restrictionValueIso T R M x y
  have hj : ev.map i.hom = j.hom := I.value_eq M x y
  have hi : ev.map i.inv ≫ ev.map i.hom = 𝟙 (ev.obj M) :=
    (ev.map_comp i.inv i.hom).symm.trans
      ((congrArg (fun f : M ⟶ M => ev.map f) i.inv_hom_id).trans (ev.map_id M))
  have hj' : j.inv ≫ j.hom = 𝟙 (ev.obj M) := j.inv_hom_id
  apply (cancel_mono j.hom).1
  exact (congrArg (fun g => ev.map i.inv ≫ g) hj.symm).trans (hi.trans hj'.symm)

end MathlibExtTest.CategoryTheory.DGRestrictionIdentity
