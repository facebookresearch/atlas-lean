/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.Inverse.Graph

open CategoryTheory CategoryTheory.Tricategory CategoryTheory.TricategoryStruct
open CategoryTheory.Pseudofunctor

noncomputable section
namespace MathlibExtTest.Tricategory.InverseGraph

universe xS wS vS uS xT wT vT uT

variable {S : Type uS} [TricategoryStruct.{xS, wS, vS, uS} S]
  {T : Type uT} [TricategoryStruct.{xT, wT, vT, uT} T]
  (F : GraphHom S T) (obj : T → S)
  (e : ∀ x, SpecifiedBiequivalence (F.obj (obj x)) x)
  (hLocal : ∀ x y : T, (F.homPf (obj x) (obj y)).IsBiequivalence)

example : GraphHom T S := inverseGraphOfChoices F obj e hLocal

example (x : T) : (inverseGraphOfChoices F obj e hLocal).obj x = obj x :=
  inverseGraphOfChoices_obj F obj e hLocal x

example (x y : T) :
    (inverseGraphOfChoices F obj e hLocal).homPf x y =
      ((preComp (e x).hom y).comp (postComp (F.obj (obj x)) (e y).inv)).comp
        (Pseudofunctor.IsBiequivalence.chosenQuasiInverse (hLocal x y)).inverse :=
  inverseGraphOfChoices_homPf F obj e hLocal x y

example (e' : ∀ x, SpecifiedBiequivalence (F.obj (obj x)) x)
    (hom_eq : ∀ x, (e x).hom = (e' x).hom) (inv_eq : ∀ x, (e x).inv = (e' x).inv) :
    inverseGraphOfChoices F obj e hLocal = inverseGraphOfChoices F obj e' hLocal :=
  inverseGraphOfChoices_eq F obj e e' hLocal hom_eq inv_eq

variable (h : IsUnderlyingGraphTriequivalenceCriterion F)

example (x : T) : SpecifiedBiequivalence (F.obj (h.chosenInverseGraphObj x)) x :=
  h.chosenInverseGraphObjSpecified x

example (x y : T) :
    Pseudofunctor (x ⟶ y) (h.chosenInverseGraphObj x ⟶ h.chosenInverseGraphObj y) :=
  h.chosenInverseGraphHomPf x y

example (x : T) : h.chosenInverseGraphHom.obj x = h.chosenInverseGraphObj x :=
  h.chosenInverseGraphHom_obj x

example (x y : T) : h.chosenInverseGraphHom.homPf x y = h.chosenInverseGraphHomPf x y :=
  h.chosenInverseGraphHom_homPf x y

#print axioms CategoryTheory.Tricategory.inverseGraphOfChoices
#print axioms CategoryTheory.Tricategory.IsUnderlyingGraphTriequivalenceCriterion.chosenInverseGraphHom

end MathlibExtTest.Tricategory.InverseGraph
