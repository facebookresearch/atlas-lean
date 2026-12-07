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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.QuasiInverse


/-!
# Chosen inverse graph of an underlying-graph triequivalence criterion

Triessential surjectivity chooses source objects over target objects.  The
local hom biequivalences provide chosen inverse pseudofunctors after native
endpoint transport.  Only two `TricategoryStruct`s, a bare `GraphHom`, and its
criterion are required.
-/

@[expose] public section

namespace CategoryTheory.Tricategory

open Bicategory Pseudofunctor TricategoryStruct

universe xS wS vS uS xT wT vT uT

variable {S : Type uS} [TricategoryStruct.{xS, wS, vS, uS} S]
variable {T : Type uT} [TricategoryStruct.{xT, wT, vT, uT} T]

/-- Construct the inverse enriched graph from actual object choices and
local hom biequivalences on selected source pairs, without reselecting objects. -/
noncomputable def inverseGraphOfChoices
    (F : GraphHom S T) (obj : T → S)
    (e : ∀ x, SpecifiedBiequivalence (F.obj (obj x)) x)
    (hLocal : ∀ x y : T, (F.homPf (obj x) (obj y)).IsBiequivalence) :
    GraphHom T S where
  obj := obj
  homPf x y :=
    ((preComp (e x).hom y).comp
      (postComp (F.obj (obj x)) (e y).inv)).comp
        (Pseudofunctor.IsBiequivalence.chosenQuasiInverse
          (hLocal x y)).inverse

/-- The object map is the supplied choice, not a new classical representative. -/
@[simp]
theorem inverseGraphOfChoices_obj
    (F : GraphHom S T) (obj : T → S)
    (e : ∀ x, SpecifiedBiequivalence (F.obj (obj x)) x)
    (hLocal : ∀ x y : T, (F.homPf (obj x) (obj y)).IsBiequivalence) (x : T) :
    (inverseGraphOfChoices F obj e hLocal).obj x = obj x :=
  rfl

/-- The complete hom pseudofunctor retains the literal native endpoint
transport and the selected local quasi-inverse. -/
@[simp]
theorem inverseGraphOfChoices_homPf
    (F : GraphHom S T) (obj : T → S)
    (e : ∀ x, SpecifiedBiequivalence (F.obj (obj x)) x)
    (hLocal : ∀ x y : T, (F.homPf (obj x) (obj y)).IsBiequivalence) (x y : T) :
    (inverseGraphOfChoices F obj e hLocal).homPf x y =
      ((preComp (e x).hom y).comp
        (postComp (F.obj (obj x)) (e y).inv)).comp
          (Pseudofunctor.IsBiequivalence.chosenQuasiInverse
            (hLocal x y)).inverse :=
  rfl

/-- Identical chosen one-cells give identical complete inverse enriched
graphs. Neither the hom/inverse nor inverse/hom cap affects the graph. -/
theorem inverseGraphOfChoices_eq
    (F : GraphHom S T) (obj : T → S)
    (e e' : ∀ x, SpecifiedBiequivalence (F.obj (obj x)) x)
    (hLocal : ∀ x y : T, (F.homPf (obj x) (obj y)).IsBiequivalence)
    (hom_eq : ∀ x, (e x).hom = (e' x).hom)
    (inv_eq : ∀ x, (e x).inv = (e' x).inv) :
    inverseGraphOfChoices F obj e hLocal =
      inverseGraphOfChoices F obj e' hLocal := by
  change
    (GraphHom.mk obj (fun x y =>
      ((preComp (e x).hom y).comp
        (postComp (F.obj (obj x)) (e y).inv)).comp
          (Pseudofunctor.IsBiequivalence.chosenQuasiInverse
            (hLocal x y)).inverse) : GraphHom T S) =
    GraphHom.mk obj (fun x y =>
      ((preComp (e' x).hom y).comp
        (postComp (F.obj (obj x)) (e' y).inv)).comp
          (Pseudofunctor.IsBiequivalence.chosenQuasiInverse
            (hLocal x y)).inverse)
  congr 1
  funext x y
  rw [hom_eq x, inv_eq y]


end CategoryTheory.Tricategory

namespace CategoryTheory.Tricategory.IsUnderlyingGraphTriequivalenceCriterion

open Bicategory Pseudofunctor TricategoryStruct

universe xS wS vS uS xT wT vT uT

variable {S : Type uS} [instS : TricategoryStruct.{xS, wS, vS, uS} S]
variable {T : Type uT} [instT : TricategoryStruct.{xT, wT, vT, uT} T]
variable {G : Tricategory.GraphHom S T}

noncomputable section

/-- The selected source object lying internally biequivalent over a target
object. -/
def chosenInverseGraphObj
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T) : S :=
  (hG.triessSurj x).choose

/-- The specified internal biequivalence from the image of the selected source
object to the supplied target object. -/
def chosenInverseGraphObjSpecified
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T) :
    SpecifiedBiequivalence (G.obj (hG.chosenInverseGraphObj x)) x := by
  let hx := (hG.triessSurj x).choose_spec
  let hfx := hx.choose_spec
  exact (IsInternalBiequivalence.exists_specified hfx).choose

/-- The inverse graph map on a target hom-bicategory: transport both endpoints
to selected image objects, then apply the chosen inverse of the local
biequivalence. -/
def chosenInverseGraphHomPf
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x y : T) :
    (x ⟶ y) ⥤ᵖ
      (hG.chosenInverseGraphObj x ⟶ hG.chosenInverseGraphObj y) :=
  (inverseGraphOfChoices G hG.chosenInverseGraphObj
    hG.chosenInverseGraphObjSpecified
    (fun p q => hG.localBiequivalence
      (hG.chosenInverseGraphObj p) (hG.chosenInverseGraphObj q))).homPf x y

/-- The selected inverse map of the underlying bicategory-enriched graphs.
This is deliberately not an inverse trihomomorphism. -/
def chosenInverseGraphHom
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) :
    Tricategory.GraphHom T S :=
  inverseGraphOfChoices G hG.chosenInverseGraphObj
    hG.chosenInverseGraphObjSpecified
    (fun p q => hG.localBiequivalence
      (hG.chosenInverseGraphObj p) (hG.chosenInverseGraphObj q))

@[simp]
theorem chosenInverseGraphHom_obj
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x : T) :
    hG.chosenInverseGraphHom.obj x = hG.chosenInverseGraphObj x :=
  rfl

@[simp]
theorem chosenInverseGraphHom_homPf
    (hG : IsUnderlyingGraphTriequivalenceCriterion G) (x y : T) :
    hG.chosenInverseGraphHom.homPf x y =
      hG.chosenInverseGraphHomPf x y :=
  rfl

end

end CategoryTheory.Tricategory.IsUnderlyingGraphTriequivalenceCriterion
