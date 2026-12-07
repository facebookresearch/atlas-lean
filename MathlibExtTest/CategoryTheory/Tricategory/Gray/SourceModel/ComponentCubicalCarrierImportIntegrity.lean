/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentAxes
import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalData
import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalAdditivity
import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalUnits
import MathlibExt.CategoryTheory.Tricategory.Gray.SourceModel.ComponentCubicalNaturality

/-!
# Ordinary import checks for component cubical composition

These checks use a Gray-category with its prescribed hom-bicategories. They retain the
reversed factor order, both strict axis actions on 2-cells and 3-cells, and the entire
specified tensorator isomorphism. No comparison with a source tricategory is assumed.
-/

namespace CategoryTheory.GrayCategory.ComponentCubicalCarrierImportIntegrity

open Category Bicategory GrayCategoryStruct

universe x w v u

attribute [local instance] GrayCategoryStruct.homBicategory
attribute [local instance] GrayCategoryStruct.homStrict

variable {T : Type u} [GrayCategory.{x, w, v} T]

/-! ## The prescribed object maps and native strict axis actions -/

example {a b : T} (p : a ⟶ b) (c : T) :
    Gray.StrictFunctor (b ⟶ c) (a ⟶ c) (fun q => p ≫ q) :=
  leftWhiskeringStrictFunctor p c

example (a : T) {b c : T} (q : b ⟶ c) :
    Gray.StrictFunctor (a ⟶ b) (a ⟶ c) (fun p => p ≫ q) :=
  rightWhiskeringStrictFunctor a q

example {a b c : T} (p : a ⟶ b) {q q' : b ⟶ c} (theta : q ⟶ q') :
    (leftWhiskeringStrictFunctor p c).map theta = p ◁ₖ theta := rfl

example {a b c : T} (q : b ⟶ c) {p p' : a ⟶ b} (eta : p ⟶ p') :
    (rightWhiskeringStrictFunctor a q).map eta = eta ▷ₖ q := rfl

example {a b c : T} (p : a ⟶ b) {q q' : b ⟶ c}
    {theta theta' : q ⟶ q'} (delta : theta ⟶ theta') :
    (leftWhiskeringStrictFunctor p c).map₂ delta = p ◁₃ₖ delta := rfl

example {a b c : T} (q : b ⟶ c) {p p' : a ⟶ b}
    {eta eta' : p ⟶ p'} (gamma : eta ⟶ eta') :
    (rightWhiskeringStrictFunctor a q).map₂ gamma = gamma ▷₃ₖ q := rfl

example {a b c : T} (p : a ⟶ b) (q : b ⟶ c) :
    (leftWhiskeringStrictFunctor p c).map (𝟙 q) = 𝟙 (p ≫ q) :=
  (leftWhiskeringStrictFunctor p c).map_id q

example {a b c : T} (p : a ⟶ b) (q : b ⟶ c) :
    (rightWhiskeringStrictFunctor a q).map (𝟙 p) = 𝟙 (p ≫ q) :=
  (rightWhiskeringStrictFunctor a q).map_id p

example {a b c : T} (p : a ⟶ b) {q q' q'' : b ⟶ c}
    (theta : q ⟶ q') (theta' : q' ⟶ q'') :
    (leftWhiskeringStrictFunctor p c).map (theta ≫ theta') =
      (p ◁ₖ theta) ≫ (p ◁ₖ theta') :=
  (leftWhiskeringStrictFunctor p c).map_comp theta theta'

example {a b c : T} (q : b ⟶ c) {p p' p'' : a ⟶ b}
    (eta : p ⟶ p') (eta' : p' ⟶ p'') :
    (rightWhiskeringStrictFunctor a q).map (eta ≫ eta') =
      (eta ▷ₖ q) ≫ (eta' ▷ₖ q) :=
  (rightWhiskeringStrictFunctor a q).map_comp eta eta'

example {a b c : T} (p : a ⟶ b) {q q' : b ⟶ c} (theta : q ⟶ q') :
    (leftWhiskeringStrictFunctor p c).map₂ (𝟙 theta) = 𝟙 (p ◁ₖ theta) :=
  (leftWhiskeringStrictFunctor p c).map₂_id theta

example {a b c : T} (q : b ⟶ c) {p p' : a ⟶ b} (eta : p ⟶ p') :
    (rightWhiskeringStrictFunctor a q).map₂ (𝟙 eta) = 𝟙 (eta ▷ₖ q) :=
  (rightWhiskeringStrictFunctor a q).map₂_id eta

example {a b c : T} (p : a ⟶ b) {q q' : b ⟶ c}
    {theta theta' theta'' : q ⟶ q'} (delta : theta ⟶ theta') (epsilon : theta' ⟶ theta'') :
    (leftWhiskeringStrictFunctor p c).map₂ (delta ≫ epsilon) =
      (p ◁₃ₖ delta) ≫ (p ◁₃ₖ epsilon) :=
  (leftWhiskeringStrictFunctor p c).map₂_comp delta epsilon

example {a b c : T} (q : b ⟶ c) {p p' : a ⟶ b}
    {eta eta' eta'' : p ⟶ p'} (gamma : eta ⟶ eta') (epsilon : eta' ⟶ eta'') :
    (rightWhiskeringStrictFunctor a q).map₂ (gamma ≫ epsilon) =
      (gamma ▷₃ₖ q) ≫ (epsilon ▷₃ₖ q) :=
  (rightWhiskeringStrictFunctor a q).map₂_comp gamma epsilon

example {a b c : T} (p : a ⟶ b) {q q' q'' : b ⟶ c}
    (theta : q ⟶ q') {rho rho' : q' ⟶ q''} (delta : rho ⟶ rho') :
    (leftWhiskeringStrictFunctor p c).map₂ (theta ◁ delta) =
      eqToHom ((leftWhiskeringStrictFunctor p c).map_comp theta rho) ≫
        ((p ◁ₖ theta) ◁ (p ◁₃ₖ delta)) ≫
          eqToHom ((leftWhiskeringStrictFunctor p c).map_comp theta rho').symm :=
  (leftWhiskeringStrictFunctor p c).map₂_whiskerLeft theta delta

example {a b c : T} (p : a ⟶ b) {q q' q'' : b ⟶ c}
    {theta theta' : q ⟶ q'} (delta : theta ⟶ theta') (rho : q' ⟶ q'') :
    (leftWhiskeringStrictFunctor p c).map₂ (delta ▷ rho) =
      eqToHom ((leftWhiskeringStrictFunctor p c).map_comp theta rho) ≫
        ((p ◁₃ₖ delta) ▷ (p ◁ₖ rho)) ≫
          eqToHom ((leftWhiskeringStrictFunctor p c).map_comp theta' rho).symm :=
  (leftWhiskeringStrictFunctor p c).map₂_whiskerRight delta rho

example {a b c : T} (q : b ⟶ c) {p p' p'' : a ⟶ b}
    (eta : p ⟶ p') {rho rho' : p' ⟶ p''} (gamma : rho ⟶ rho') :
    (rightWhiskeringStrictFunctor a q).map₂ (eta ◁ gamma) =
      eqToHom ((rightWhiskeringStrictFunctor a q).map_comp eta rho) ≫
        ((eta ▷ₖ q) ◁ (gamma ▷₃ₖ q)) ≫
          eqToHom ((rightWhiskeringStrictFunctor a q).map_comp eta rho').symm :=
  (rightWhiskeringStrictFunctor a q).map₂_whiskerLeft eta gamma

example {a b c : T} (q : b ⟶ c) {p p' p'' : a ⟶ b}
    {eta eta' : p ⟶ p'} (gamma : eta ⟶ eta') (rho : p' ⟶ p'') :
    (rightWhiskeringStrictFunctor a q).map₂ (gamma ▷ rho) =
      eqToHom ((rightWhiskeringStrictFunctor a q).map_comp eta rho) ≫
        ((gamma ▷₃ₖ q) ▷ (rho ▷ₖ q)) ≫
          eqToHom ((rightWhiskeringStrictFunctor a q).map_comp eta' rho).symm :=
  (rightWhiskeringStrictFunctor a q).map₂_whiskerRight gamma rho

/-! ## The ordinary Mathlib bridge keeps the object and higher-cell actions -/

example {a b : T} (p : a ⟶ b) (c : T) : StrictPseudofunctor (b ⟶ c) (a ⟶ c) :=
  (leftWhiskeringStrictFunctor p c).toStrictPseudofunctor

example (a : T) {b c : T} (q : b ⟶ c) : StrictPseudofunctor (a ⟶ b) (a ⟶ c) :=
  (rightWhiskeringStrictFunctor a q).toStrictPseudofunctor

example {a b c : T} (p : a ⟶ b) (q : b ⟶ c) :
    (leftWhiskeringStrictFunctor p c).toStrictPseudofunctor.obj q = p ≫ q := rfl

example {a b c : T} (p : a ⟶ b) (q : b ⟶ c) :
    (rightWhiskeringStrictFunctor a q).toStrictPseudofunctor.obj p = p ≫ q := rfl

/-! ## Reversed-factor cubical data and the complete tensorator -/

example (a b c : T) :
    Gray.CubicalData (b ⟶ c) (a ⟶ b) (a ⟶ c) (fun q p => p ≫ q) :=
  sourceCubicalData a b c

example (a b c : T) (p : a ⟶ b) :
    (sourceCubicalData a b c).left p = leftWhiskeringStrictFunctor p c := rfl

example (a b c : T) (q : b ⟶ c) :
    (sourceCubicalData a b c).right q = rightWhiskeringStrictFunctor a q := rfl

example {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    (sourceCubicalData a b c).γ theta eta = tensorator eta theta :=
  sourceCubicalData_tensorator eta theta

example {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    (eta ▷ₖ q) ≫ (p' ◁ₖ theta) ≅ (p ◁ₖ theta) ≫ (eta ▷ₖ q') :=
  (sourceCubicalData a b c).γ theta eta

example {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    ((sourceCubicalData a b c).γ theta eta).hom = (tensorator eta theta).hom := rfl

example {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    ((sourceCubicalData a b c).γ theta eta).inv = (tensorator eta theta).inv := rfl

example {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    ((sourceCubicalData a b c).γ theta eta).hom ≫
      ((sourceCubicalData a b c).γ theta eta).inv = 𝟙 _ :=
  ((sourceCubicalData a b c).γ theta eta).hom_inv_id

example {a b c : T} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (eta : p ⟶ p') (theta : q ⟶ q') :
    ((sourceCubicalData a b c).γ theta eta).inv ≫
      ((sourceCubicalData a b c).γ theta eta).hom = 𝟙 _ :=
  ((sourceCubicalData a b c).γ theta eta).inv_hom_id

/-! ## Both full additivity pastings, both unit values and simultaneous naturality -/

example {a b c : T} {q q' q'' : b ⟶ c}
    (theta : q ⟶ q') (theta' : q' ⟶ q'') {p p' : a ⟶ b} (eta : p ⟶ p') :
    let F := sourceCubicalData a b c
    (F.γ (theta ≫ theta') eta).hom =
      eqToHom (by simp) ≫ ((F.γ theta eta).hom ▷ (F.left p').map theta') ≫
        eqToHom (Category.assoc _ _ _) ≫ ((F.left p).map theta ◁ (F.γ theta' eta).hom) ≫
        eqToHom (by simp) :=
  sourceCubicalData_comp_first theta theta' eta

example {a b c : T} {q q' : b ⟶ c} (theta : q ⟶ q')
    {p p' p'' : a ⟶ b} (eta : p ⟶ p') (eta' : p' ⟶ p'') :
    let F := sourceCubicalData a b c
    (F.γ theta (eta ≫ eta')).hom =
      eqToHom (by simp) ≫ ((F.right q).map eta ◁ (F.γ theta eta').hom) ≫
        eqToHom (Category.assoc _ _ _).symm ≫ ((F.γ theta eta).hom ▷ (F.right q').map eta') ≫
        eqToHom (by simp) :=
  sourceCubicalData_comp_second theta eta eta'

example {a b c : T} (q : b ⟶ c) {p p' : a ⟶ b} (eta : p ⟶ p') :
    ((sourceCubicalData a b c).γ (𝟙 q) eta).hom = eqToHom (by simp) :=
  sourceCubicalData_id_first q eta

example {a b c : T} {q q' : b ⟶ c} (theta : q ⟶ q') (p : a ⟶ b) :
    ((sourceCubicalData a b c).γ theta (𝟙 p)).hom = eqToHom (by simp) :=
  sourceCubicalData_id_second theta p

example {a b c : T} {p p' : a ⟶ b} {eta eta' : p ⟶ p'} (gamma : eta ⟶ eta')
    {q q' : b ⟶ c} {theta theta' : q ⟶ q'} (delta : theta ⟶ theta') :
    (((gamma ▷₃ₖ q) ▷ (p' ◁ₖ theta)) ≫
        ((eta' ▷ₖ q) ◁ (p' ◁₃ₖ delta))) ≫ (tensorator eta' theta').hom =
      (tensorator eta theta).hom ≫
        (((p ◁₃ₖ delta) ▷ (eta ▷ₖ q')) ≫ ((p ◁ₖ theta') ◁ (gamma ▷₃ₖ q'))) :=
  sourceCubicalData_naturality gamma delta

end CategoryTheory.GrayCategory.ComponentCubicalCarrierImportIntegrity
