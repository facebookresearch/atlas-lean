/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
-/

module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Associative invertible actions of a normalized unit

For `unit : T ≅ 𝟙 d`, an invertible left action associative for
`mu = whiskerLeftIso T unit ≪≫ ρ_ T` is the canonical left action. The right
version uses `mu = whiskerRightIso unit T ≪≫ λ_ T`. These are conditions on the
specified multiplication and action; no concrete dual-pair equation is assumed.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.AssociativeUnitActions

open Bicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] {d e : M}
  (T : d ⟶ d) (unit : T ≅ 𝟙 d)

/-- For `T : d ⟶ d`, `leftFunctor T : (d ⟶ e) ⥤ (d ⟶ e)` is precomposition with `T` (`precomp e T`),
sending `F` to `T ≫ F`. -/
def leftFunctor : (d ⟶ e) ⥤ (d ⟶ e) := precomp e T

/-- For `T : d ⟶ d` with `unit : T ≅ 𝟙 d`, the natural isomorphism `leftFunctor T ≅ 𝟭 (d ⟶ e)`,
`T ≫ F ≅ 𝟙 d ≫ F ≅ F`: precomposition with `unit` followed by the left unitor
(`(precomposing d d e).mapIso unit ≪≫ leftUnitorNatIso d e`). -/
def leftFunctorIso : leftFunctor (e := e) T ≅ 𝟭 (d ⟶ e) :=
  (precomposing d d e).mapIso unit ≪≫ leftUnitorNatIso d e

/-- For `T : d ⟶ d`, `rightFunctor T : (e ⟶ d) ⥤ (e ⟶ d)` is postcomposition with `T`
(`postcomp e T`), sending `F` to `F ≫ T`. -/
def rightFunctor : (e ⟶ d) ⥤ (e ⟶ d) := postcomp e T

/-- For `T : d ⟶ d` with `unit : T ≅ 𝟙 d`, the natural isomorphism `rightFunctor T ≅ 𝟭 (e ⟶ d)`,
`F ≫ T ≅ F ≫ 𝟙 d ≅ F`: postcomposition with `unit` followed by the right unitor
(`(postcomposing e d d).mapIso unit ≪≫ rightUnitorNatIso e d`). -/
def rightFunctorIso : rightFunctor (e := e) T ≅ 𝟭 (e ⟶ d) :=
  (postcomposing e d d).mapIso unit ≪≫ rightUnitorNatIso e d

/-- For `T : d ⟶ d` with `unit : T ≅ 𝟙 d`, precomposition with `T`,
`leftFunctor T : (d ⟶ e) ⥤ (d ⟶ e)`, is fully faithful: transported from the identity functor along
`(leftFunctorIso T unit).symm`. -/
def leftFullyFaithful : (leftFunctor (e := e) T).FullyFaithful :=
  (Functor.FullyFaithful.id (d ⟶ e)).ofIso (leftFunctorIso T unit).symm

/-- For `T : d ⟶ d` with `unit : T ≅ 𝟙 d`, postcomposition with `T`,
`rightFunctor T : (e ⟶ d) ⥤ (e ⟶ d)`, is fully faithful: transported from the identity functor along
`(rightFunctorIso T unit).symm`. -/
def rightFullyFaithful : (rightFunctor (e := e) T).FullyFaithful :=
  (Functor.FullyFaithful.id (e ⟶ d)).ofIso (rightFunctorIso T unit).symm

/-- For `T : d ⟶ d` with `unit : T ≅ 𝟙 d` and `F : d ⟶ e`, the canonical left action
`leftCanonical T unit F : T ≫ F ≅ F` is the composite `whiskerRightIso unit F ≪≫ λ_ F`. -/
def leftCanonical (F : d ⟶ e) : T ≫ F ≅ F := whiskerRightIso unit F ≪≫ λ_ F

/-- For `T : d ⟶ d` with `unit : T ≅ 𝟙 d` and `F : e ⟶ d`, the canonical right action
`rightCanonical T unit F : F ≫ T ≅ F` is the composite `whiskerLeftIso F unit ≪≫ ρ_ F`. -/
def rightCanonical (F : e ⟶ d) : F ≫ T ≅ F := whiskerLeftIso F unit ≪≫ ρ_ F

/-- Let `T : d ⟶ d` with `unit : T ≅ 𝟙 d`. If `mu = whiskerLeftIso T unit ≪≫ ρ_ T`, then for every
`F : d ⟶ e`, `whiskerRightIso mu F = α_ T T F ≪≫ whiskerLeftIso T (leftCanonical T unit F)`. -/
theorem leftCanonical_face (mu : T ≫ T ≅ T)
    (hmu : whiskerLeftIso T unit ≪≫ ρ_ T = mu) (F : d ⟶ e) :
    whiskerRightIso mu F = α_ T T F ≪≫ whiskerLeftIso T (leftCanonical T unit F) := by
  subst mu
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, leftCanonical,
    comp_whiskerRight, whiskerLeft_comp]
  rw [← Category.assoc, ← associator_naturality_middle, Category.assoc, triangle]

/-- Let `T : d ⟶ d` with `unit : T ≅ 𝟙 d`. If `mu = whiskerRightIso unit T ≪≫ λ_ T`, then for every
`F : e ⟶ d`, `α_ F T T ≪≫ whiskerLeftIso F mu = whiskerRightIso (rightCanonical T unit F) T`. -/
theorem rightCanonical_face (mu : T ≫ T ≅ T)
    (hmu : whiskerRightIso unit T ≪≫ λ_ T = mu) (F : e ⟶ d) :
    α_ F T T ≪≫ whiskerLeftIso F mu = whiskerRightIso (rightCanonical T unit F) T := by
  subst mu
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, rightCanonical,
    comp_whiskerRight, whiskerLeft_comp]
  rw [← Category.assoc, ← associator_naturality_middle, Category.assoc, triangle]

/-- If `mu = whiskerLeftIso T unit ≪≫ ρ_ T`, every invertible left action
associative for `mu` equals `leftCanonical T unit F`. -/
theorem leftAction_unique (mu : T ≫ T ≅ T)
    (hmu : whiskerLeftIso T unit ≪≫ ρ_ T = mu) (F : d ⟶ e) (action : T ≫ F ≅ F)
    (hassoc : whiskerRightIso mu F ≪≫ action =
      α_ T T F ≪≫ whiskerLeftIso T action ≪≫ action) :
    action = leftCanonical T unit F := by
  have h : whiskerRightIso mu F = α_ T T F ≪≫ whiskerLeftIso T action := by
    apply Iso.ext
    apply (cancel_mono action.hom).mp
    simpa only [Iso.trans_hom, Category.assoc] using congrArg Iso.hom hassoc
  have hmap : whiskerLeftIso T action = whiskerLeftIso T (leftCanonical T unit F) := by
    apply Iso.ext
    apply (cancel_epi (α_ T T F).hom).mp
    exact (congrArg Iso.hom h).symm.trans (congrArg Iso.hom (leftCanonical_face T unit mu hmu F))
  apply Iso.ext
  exact (leftFullyFaithful (e := e) T unit).map_injective (congrArg Iso.hom hmap)

/-- If `mu = whiskerRightIso unit T ≪≫ λ_ T`, every invertible right action
associative for `mu` equals `rightCanonical T unit F`. -/
theorem rightAction_unique (mu : T ≫ T ≅ T)
    (hmu : whiskerRightIso unit T ≪≫ λ_ T = mu) (F : e ⟶ d) (action : F ≫ T ≅ F)
    (hassoc : α_ F T T ≪≫ whiskerLeftIso F mu ≪≫ action =
      whiskerRightIso action T ≪≫ action) :
    action = rightCanonical T unit F := by
  have h : α_ F T T ≪≫ whiskerLeftIso F mu = whiskerRightIso action T := by
    apply Iso.ext
    apply (cancel_mono action.hom).mp
    simpa only [Iso.trans_hom, Category.assoc] using congrArg Iso.hom hassoc
  have hmap : whiskerRightIso action T = whiskerRightIso (rightCanonical T unit F) T :=
    h.symm.trans (rightCanonical_face T unit mu hmu F)
  apply Iso.ext
  exact (rightFullyFaithful (e := e) T unit).map_injective (congrArg Iso.hom hmap)

end CategoryTheory.Bicategory.AssociativeUnitActions
