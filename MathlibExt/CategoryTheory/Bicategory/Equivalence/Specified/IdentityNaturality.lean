/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.EqToHom
public import MathlibExt.CategoryTheory.Bicategory.UnitorsRecipe.EndpointTransport

/-! Full inverse naturality squares for the actual identity adjoint equivalences. -/

@[expose] public section

namespace CategoryTheory.Bicategory.Equivalence

open Bicategory

universe w v u

variable {E : Type u} [Bicategory.{w, v} E]

set_option backward.isDefEq.respectTransparency false in
/-- The original reflexive equality adjunction equals the identity in all four data fields. -/
theorem eqToEquiv_refl_eq_id (x : E) :
    eqToEquiv (rfl : x = x) = Equivalence.id x := by
  apply Equivalence.eq_of_fields (eqToEquiv (rfl : x = x)) (Equivalence.id x)
    rfl rfl HEq.rfl
  apply heq_of_eq
  apply Iso.ext
  dsimp only [eqToEquiv, Equivalence.mkOfAdjointifyCounit, Equivalence.id, adjointifyCounit,
    rightZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory_coherence

end CategoryTheory.Bicategory.Equivalence


namespace CategoryTheory.Bicategory.SpecifiedEquivalence

open Bicategory

universe w v u

/-- Both weak-unitor frames of an arbitrary identity-adjunction inverse square. -/
theorem inverseNaturalityIso_id {D : Type u} [Bicategory.{w, v} D]
    {x y : D} (p q : x ⟶ y) (N : p ≫ 𝟙 y ≅ 𝟙 x ≫ q) :
    SpecifiedEquivalence.inverseNaturalityIso
      (Bicategory.Equivalence.id x).toSpecified (Bicategory.Equivalence.id y).toSpecified p q N =
        ρ_ q ≪≫ (λ_ q).symm ≪≫ N.symm ≪≫ ρ_ p ≪≫ (λ_ p).symm := by
  apply Iso.ext
  dsimp only [SpecifiedEquivalence.inverseNaturalityIso,
    SpecifiedEquivalence.bendL, SpecifiedEquivalence.bendR,
    Bicategory.Equivalence.toSpecified, SpecifiedEquivalence.ofEquivalence,
    Bicategory.Equivalence.id, bicategoricalIsoComp, bicategoricalComp,
    Iso.trans, Iso.symm, Iso.refl, whiskerLeftIso, whiskerRightIso, BicategoricalCoherence.iso]
  bicategory

/-- Reversing the actual identity-adjunction square twice recovers the given whole Iso. -/
theorem inverseNaturalityIso_id_twice {D : Type u} [Bicategory.{w, v} D]
    {x y : D} (p q : x ⟶ y) (N : p ≫ 𝟙 y ≅ 𝟙 x ≫ q) :
    SpecifiedEquivalence.inverseNaturalityIso
      (Bicategory.Equivalence.id x).toSpecified (Bicategory.Equivalence.id y).toSpecified q p
      (SpecifiedEquivalence.inverseNaturalityIso
        (Bicategory.Equivalence.id x).toSpecified
          (Bicategory.Equivalence.id y).toSpecified p q N) = N := by
  rw [inverseNaturalityIso_id, inverseNaturalityIso_id]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  bicategory

noncomputable section

/-- Reverse the given whole square through the actual equality-induced adjoints. -/
def eqSquareMate {D : Type u} [Bicategory.{w, v} D]
    {X0 X1 Y0 Y1 : D} (hX : X0 = X1) (hY : Y0 = Y1)
    (p : X0 ⟶ Y0) (q : X1 ⟶ Y1)
    (N : p ≫ eqToHom hY ≅ eqToHom hX ≫ q) :
    q ≫ eqToHom hY.symm ≅ eqToHom hX.symm ≫ p := by
  let eX := Bicategory.Equivalence.eqToEquiv hX
  let eY := Bicategory.Equivalence.eqToEquiv hY
  let forward : p ≫ eY.hom ≅ eX.hom ≫ q :=
    whiskerLeftIso p (eqToIso (Bicategory.Equivalence.eqToEquiv_hom hY)) ≪≫ N ≪≫
      whiskerRightIso (eqToIso (Bicategory.Equivalence.eqToEquiv_hom hX)).symm q
  let inverse := SpecifiedEquivalence.inverseNaturalityIso eX.toSpecified eY.toSpecified p q forward
  exact whiskerLeftIso q (eqToIso (Bicategory.Equivalence.eqToEquiv_inv hY)).symm ≪≫
    inverse ≪≫ whiskerRightIso (eqToIso (Bicategory.Equivalence.eqToEquiv_inv hX)) p

/-- Reverse a square through the same actual opposite equality adjoints. -/
def oppositeEqSquareMate {D : Type u} [Bicategory.{w, v} D]
    {X0 X1 Y0 Y1 : D} (hX : X0 = X1) (hY : Y0 = Y1)
    (p : X1 ⟶ Y1) (q : X0 ⟶ Y0)
    (N : p ≫ eqToHom hY.symm ≅ eqToHom hX.symm ≫ q) :
    q ≫ eqToHom hY ≅ eqToHom hX ≫ p := by
  let eX := (Bicategory.Equivalence.eqToEquiv hX).symm
  let eY := (Bicategory.Equivalence.eqToEquiv hY).symm
  let forward : p ≫ eY.hom ≅ eX.hom ≫ q :=
    whiskerLeftIso p (eqToIso (Bicategory.Equivalence.eqToEquiv_inv hY)) ≪≫ N ≪≫
      whiskerRightIso (eqToIso (Bicategory.Equivalence.eqToEquiv_inv hX)).symm q
  let inverse := SpecifiedEquivalence.inverseNaturalityIso eX.toSpecified eY.toSpecified p q forward
  exact whiskerLeftIso q (eqToIso (Bicategory.Equivalence.eqToEquiv_hom hY)).symm ≪≫
    inverse ≪≫ whiskerRightIso (eqToIso (Bicategory.Equivalence.eqToEquiv_hom hX)) p

set_option backward.isDefEq.respectTransparency false in
/-- At freely supplied reflexive boundaries the actual mate retains exactly the identity caps. -/
theorem eqSquareMate_refl {D : Type u} [Bicategory.{w, v} D]
    {x y : D} (p q : x ⟶ y) (N : p ≫ 𝟙 y ≅ 𝟙 x ≫ q) :
    eqSquareMate rfl rfl p q N = SpecifiedEquivalence.inverseNaturalityIso
      (Bicategory.Equivalence.id x).toSpecified
        (Bicategory.Equivalence.id y).toSpecified p q N := by
  let eX := Bicategory.Equivalence.eqToEquiv (rfl : x = x)
  let eY := Bicategory.Equivalence.eqToEquiv (rfl : y = y)
  let forward : p ≫ eY.hom ≅ eX.hom ≫ q :=
    whiskerLeftIso p (eqToIso (Bicategory.Equivalence.eqToEquiv_hom (rfl : y = y))) ≪≫ N ≪≫
      whiskerRightIso (eqToIso (Bicategory.Equivalence.eqToEquiv_hom (rfl : x = x))).symm q
  let inverse := SpecifiedEquivalence.inverseNaturalityIso eX.toSpecified eY.toSpecified p q forward
  have hN : forward = N := by
    apply Iso.ext
    change p ◁ 𝟙 (𝟙 y) ≫ N.hom ≫ 𝟙 (𝟙 x) ▷ q = N.hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  have hBody : eqSquareMate rfl rfl p q N = inverse := by
    apply Iso.ext
    change q ◁ 𝟙 (𝟙 y) ≫ inverse.hom ≫ 𝟙 (𝟙 x) ▷ p = inverse.hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp]
    exact Category.comp_id inverse.hom
  have hInverse := SpecifiedEquivalence.inverseNaturalityIso_heq
    eX.toSpecified (Bicategory.Equivalence.id x).toSpecified
    eY.toSpecified (Bicategory.Equivalence.id y).toSpecified
    p p q q forward N
    (congrArg Bicategory.Equivalence.toSpecified (Bicategory.Equivalence.eqToEquiv_refl_eq_id x))
    (congrArg Bicategory.Equivalence.toSpecified (Bicategory.Equivalence.eqToEquiv_refl_eq_id y))
    rfl rfl (heq_of_eq hN)
  exact hBody.trans (eq_of_heq hInverse)

set_option backward.isDefEq.respectTransparency false in
/-- The opposite equality adjoints retain all identity caps at reflexive boundaries. -/
theorem oppositeEqSquareMate_refl {D : Type u} [Bicategory.{w, v} D]
    {x y : D} (p q : x ⟶ y) (N : p ≫ 𝟙 y ≅ 𝟙 x ≫ q) :
    oppositeEqSquareMate rfl rfl p q N = SpecifiedEquivalence.inverseNaturalityIso
      (Bicategory.Equivalence.id x).toSpecified
        (Bicategory.Equivalence.id y).toSpecified p q N := by
  let eX := (Bicategory.Equivalence.eqToEquiv (rfl : x = x)).symm
  let eY := (Bicategory.Equivalence.eqToEquiv (rfl : y = y)).symm
  let forward : p ≫ eY.hom ≅ eX.hom ≫ q :=
    whiskerLeftIso p (eqToIso (Bicategory.Equivalence.eqToEquiv_inv (rfl : y = y))) ≪≫ N ≪≫
      whiskerRightIso (eqToIso (Bicategory.Equivalence.eqToEquiv_inv (rfl : x = x))).symm q
  let inverse := SpecifiedEquivalence.inverseNaturalityIso eX.toSpecified eY.toSpecified p q forward
  have hN : forward = N := by
    apply Iso.ext
    change p ◁ 𝟙 (𝟙 y) ≫ N.hom ≫ 𝟙 (𝟙 x) ▷ q = N.hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
  have hBody : oppositeEqSquareMate rfl rfl p q N = inverse := by
    apply Iso.ext
    change q ◁ 𝟙 (𝟙 y) ≫ inverse.hom ≫ 𝟙 (𝟙 x) ▷ p = inverse.hom
    simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp]
    exact Category.comp_id inverse.hom
  have hX : eX = Bicategory.Equivalence.id x :=
    (congrArg Bicategory.Equivalence.symm (Bicategory.Equivalence.eqToEquiv_refl_eq_id x)).trans rfl
  have hY : eY = Bicategory.Equivalence.id y :=
    (congrArg Bicategory.Equivalence.symm (Bicategory.Equivalence.eqToEquiv_refl_eq_id y)).trans rfl
  have hInverse := SpecifiedEquivalence.inverseNaturalityIso_heq
    eX.toSpecified (Bicategory.Equivalence.id x).toSpecified
    eY.toSpecified (Bicategory.Equivalence.id y).toSpecified
    p p q q forward N
    (congrArg Bicategory.Equivalence.toSpecified hX)
    (congrArg Bicategory.Equivalence.toSpecified hY) rfl rfl (heq_of_eq hN)
  exact hBody.trans (eq_of_heq hInverse)

set_option backward.isDefEq.respectTransparency false in
/-- The two original reversals recover the given whole square, including its boundary caps. -/
theorem oppositeEqSquareMate_eqSquareMate {D : Type u} [Bicategory.{w, v} D]
    {X0 X1 Y0 Y1 : D} (hX : X0 = X1) (hY : Y0 = Y1)
    (p : X0 ⟶ Y0) (q : X1 ⟶ Y1)
    (N : p ≫ eqToHom hY ≅ eqToHom hX ≫ q) :
    oppositeEqSquareMate hX hY q p (eqSquareMate hX hY p q N) = N := by
  cases hX
  cases hY
  let EX := (Bicategory.Equivalence.id X0).toSpecified
  let EY := (Bicategory.Equivalence.id Y0).toSpecified
  let I := SpecifiedEquivalence.inverseNaturalityIso EX EY p q N
  have hFirst : eqSquareMate rfl rfl p q N = I := eqSquareMate_refl p q N
  have hMapped := congrArg
    (fun T : q ≫ 𝟙 Y0 ≅ 𝟙 X0 ≫ p => oppositeEqSquareMate rfl rfl q p T) hFirst
  exact hMapped.trans ((oppositeEqSquareMate_refl q p I).trans
    (inverseNaturalityIso_id_twice p q N))

end
end CategoryTheory.Bicategory.SpecifiedEquivalence
