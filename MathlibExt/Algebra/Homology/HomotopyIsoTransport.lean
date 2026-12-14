/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Native homotopy data under source and target isomorphisms

Precomposition and postcomposition by actual complex isomorphisms give
an equivalence of native homotopy data. The inverse uses their inverse
maps and native zero homotopies for the endpoint identities. Its Hom
cochain is the original cochain composed with the same original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory

namespace Homotopy

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {ι : Type w} {c : ComplexShape ι}
  {C C' A A' : HomologicalComplex V c}

/-- Actual source and target complex isomorphisms transport native homotopy data. -/
def equivOfIso (eC : C' ≅ C) (eA : A ≅ A') (f g : C ⟶ A) :
    Homotopy f g ≃
      Homotopy ((eC.hom ≫ f) ≫ eA.hom) ((eC.hom ≫ g) ≫ eA.hom) where
  toFun h := (h.compLeft eC.hom).compRight eA.hom
  invFun h := by
    have hf : (eC.inv ≫ ((eC.hom ≫ f) ≫ eA.hom)) ≫ eA.inv = f := by
      simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
        Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Category.comp_id]
    have hg : (eC.inv ≫ ((eC.hom ≫ g) ≫ eA.hom)) ≫ eA.inv = g := by
      simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
        Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Category.comp_id]
    exact (Homotopy.ofEq hf.symm).trans
      (((h.compLeft eC.inv).compRight eA.inv).trans (Homotopy.ofEq hg))
  left_inv h := by
    apply Homotopy.ext
    funext i j
    change 0 +
      (((eC.inv.f i ≫ ((eC.hom.f i ≫ h.hom i j) ≫ eA.hom.f j)) ≫ eA.inv.f j) + 0) =
        h.hom i j
    rw [zero_add, add_zero]
    have hC : eC.inv.f i ≫ eC.hom.f i = 𝟙 (C.X i) := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k : C ⟶ C => k.f i) eC.inv_hom_id
    have hA : eA.hom.f j ≫ eA.inv.f j = 𝟙 (A.X j) := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k : A ⟶ A => k.f j) eA.hom_inv_id
    calc
      _ = (eC.inv.f i ≫ eC.hom.f i) ≫ h.hom i j ≫ (eA.hom.f j ≫ eA.inv.f j) := by
        simp only [Category.assoc]
      _ = h.hom i j := by rw [hC, hA, Category.id_comp, Category.comp_id]
  right_inv h := by
    apply Homotopy.ext
    funext i j
    change (eC.hom.f i ≫
      (0 + (((eC.inv.f i ≫ h.hom i j) ≫ eA.inv.f j) + 0))) ≫ eA.hom.f j = h.hom i j
    rw [zero_add, add_zero]
    have hC : eC.hom.f i ≫ eC.inv.f i = 𝟙 (C'.X i) := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k : C' ⟶ C' => k.f i) eC.hom_inv_id
    have hA : eA.inv.f j ≫ eA.hom.f j = 𝟙 (A'.X j) := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun k : A' ⟶ A' => k.f j) eA.inv_hom_id
    calc
      _ = (eC.hom.f i ≫ eC.inv.f i) ≫ h.hom i j ≫ (eA.inv.f j ≫ eA.hom.f j) := by
        simp only [Category.assoc]
      _ = h.hom i j := by rw [hC, hA, Category.id_comp, Category.comp_id]

/-- The transported data use the original isomorphism components in every bidegree. -/
@[simp]
theorem equivOfIso_hom (eC : C' ≅ C) (eA : A ≅ A') {f g : C ⟶ A}
    (h : Homotopy f g) (i j : ι) :
    (equivOfIso eC eA f g h).hom i j = (eC.hom.f i ≫ h.hom i j) ≫ eA.hom.f j := rfl

/-- The inverse data use the actual inverse isomorphism components. -/
@[simp]
theorem equivOfIso_symm_hom (eC : C' ≅ C) (eA : A ≅ A') {f g : C ⟶ A}
    (h : Homotopy ((eC.hom ≫ f) ≫ eA.hom) ((eC.hom ≫ g) ≫ eA.hom)) (i j : ι) :
    ((equivOfIso eC eA f g).symm h).hom i j = (eC.inv.f i ≫ h.hom i j) ≫ eA.inv.f j := by
  change 0 + (((eC.inv.f i ≫ h.hom i j) ≫ eA.inv.f j) + 0) = _
  rw [zero_add, add_zero]

/-- Identity complex isomorphisms preserve the original native homotopy data. -/
@[simp]
theorem equivOfIso_refl {f g : C ⟶ A} (h : Homotopy f g) :
    equivOfIso (Iso.refl C) (Iso.refl A) f g h = h := by
  apply Homotopy.ext
  funext i j
  simp only [equivOfIso_hom, Iso.refl_hom, HomologicalComplex.id_f,
    Category.id_comp, Category.comp_id]

variable {C'' A'' : HomologicalComplex V c}

/-- Composition of endpoint isomorphisms composes the same original homotopy components. -/
theorem equivOfIso_trans_hom (eC : C' ≅ C) (eC' : C'' ≅ C')
    (eA : A ≅ A') (eA' : A' ≅ A'') {f g : C ⟶ A} (h : Homotopy f g) (i j : ι) :
    (equivOfIso (eC' ≪≫ eC) (eA ≪≫ eA') f g h).hom i j =
      (equivOfIso eC' eA' ((eC.hom ≫ f) ≫ eA.hom) ((eC.hom ≫ g) ≫ eA.hom)
        (equivOfIso eC eA f g h)).hom i j := by
  simp only [equivOfIso_hom, Iso.trans_hom, HomologicalComplex.comp_f, Category.assoc]

end Homotopy

namespace CochainComplex.HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {C C' A A' : CochainComplex V ℤ}

/-- The transported homotopy cochain is native composition with the actual endpoint maps. -/
theorem ofHomotopy_equivOfIso (eC : C' ≅ C) (eA : A ≅ A') {f g : C ⟶ A}
    (h : Homotopy f g) :
    ofHomotopy (Homotopy.equivOfIso eC eA f g h) =
      ((ofHom eC.hom).comp (ofHomotopy h) (zero_add (-1))).comp
        (ofHom eA.hom) (add_zero (-1)) := by
  apply Cochain.ext
  intro p q hpq
  simp only [ofHomotopy, Cochain.mk_v, Homotopy.equivOfIso_hom,
    Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v]

end CochainComplex.HomComplex.Cochain
