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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.MappedNaturalityFrames
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans.VerticalPasting

/-!
# Mapped composition of naturality squares

The native strong transformation and its given pseudofunctors retain their
actual components, map comparisons, selected isomorphisms and full naturality
equations. These operations are defined over arbitrary bicategories, with
independent source and target universes.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

private theorem framedIso_hom {B : Type*} [Bicategory B]
    {a b c d : B} {p : a ⟶ b} {q : c ⟶ d}
    {x x' : a ⟶ c} {y y' : b ⟶ d}
    (K : x ≅ x') (L : y ≅ y') (N : p ≫ y' ≅ x' ≫ q)
    (S : p ≫ y ≅ x ≫ q)
    (hS : S = whiskerLeftIso p L ≪≫ N ≪≫ whiskerRightIso K.symm q) :
    S.hom ≫ K.hom ▷ q = p ◁ L.hom ≫ N.hom := by
  rw [hS]
  let W := whiskerRightIso K q
  change (p ◁ L.hom ≫ N.hom ≫ W.inv) ≫ W.hom = p ◁ L.hom ≫ N.hom
  simp only [Category.assoc, W.inv_hom_id, Category.comp_id]

private theorem framedIso_comp {B : Type*} [Bicategory B]
    {a b c d : B} {p : a ⟶ b} {q : c ⟶ d}
    {x0 x1 x2 : a ⟶ c} {y0 y1 y2 : b ⟶ d}
    (K : x0 ≅ x1) (L : y0 ≅ y1) (K' : x1 ≅ x2) (L' : y1 ≅ y2)
    (M : p ≫ y0 ≅ x0 ≫ q) (N : p ≫ y1 ≅ x1 ≫ q) (O : p ≫ y2 ≅ x2 ≫ q)
    (hM : M ≪≫ whiskerRightIso K q = whiskerLeftIso p L ≪≫ N)
    (hN : N ≪≫ whiskerRightIso K' q = whiskerLeftIso p L' ≪≫ O) :
    M ≪≫ whiskerRightIso (K ≪≫ K') q = whiskerLeftIso p (L ≪≫ L') ≪≫ O := by
  have hRight : whiskerRightIso (K ≪≫ K') q =
      whiskerRightIso K q ≪≫ whiskerRightIso K' q := by
    apply Iso.ext
    exact comp_whiskerRight K.hom K'.hom q
  have hLeft : whiskerLeftIso p (L ≪≫ L') =
      whiskerLeftIso p L ≪≫ whiskerLeftIso p L' := by
    apply Iso.ext
    exact whiskerLeft_comp p L.hom L'.hom
  rw [hRight, ← Iso.trans_assoc, hM, Iso.trans_assoc, hN, ← Iso.trans_assoc, ← hLeft]

private theorem iso_bookends_cancel {H : Type*} [Category H]
    {x y z w : H} (L : x ≅ y) (M : x ≅ z) (R : z ≅ w) :
    L ≪≫ (L.symm ≪≫ M ≪≫ R) ≪≫ R.symm = M := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

universe wC vC uC wD vD uD wE vE uE

variable {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {E : Type uE} [Bicategory.{wE, vE} E]
  {P Q R : C ⥤ᵖ D} (F : D ⥤ᵖ E)
  (τ : P.comp F ⟶ Q.comp F) (σ : Q.comp F ⟶ R.comp F)

/-- The actual source compositor pastes the two independently retained component comparisons. -/
def mappedCompositeComponent {X : C}
    (c : P.obj X ⟶ Q.obj X) (d : Q.obj X ⟶ R.obj X)
    (K : F.map c ≅ τ.app X) (L : F.map d ≅ σ.app X) :
    F.map (c ≫ d) ≅ (τ ≫ σ).app X :=
  F.mapComp c d ≪≫ Bicategory.twoFactorComparisonIso K L

/-- The whole original two-square image is the genuine native composite source square with all κ frames. -/
theorem mapped_composite_naturality {X Y : C} (u : X ⟶ Y)
    (cX : P.obj X ⟶ Q.obj X) (cY : P.obj Y ⟶ Q.obj Y)
    (dX : Q.obj X ⟶ R.obj X) (dY : Q.obj Y ⟶ R.obj Y)
    (K : F.map cX ≅ τ.app X) (K' : F.map cY ≅ τ.app Y)
    (L : F.map dX ≅ σ.app X) (L' : F.map dY ≅ σ.app Y)
    (n : P.map u ≫ cY ≅ cX ≫ Q.map u)
    (m : Q.map u ≫ dY ≅ dX ≫ R.map u)
    (hn : F.mapSquare n =
      sourceSquareIso τ u K K' (Iso.refl (F.map (P.map u)))
        (Iso.refl (F.map (Q.map u))))
    (hm : F.mapSquare m =
      sourceSquareIso σ u L L' (Iso.refl (F.map (Q.map u)))
        (Iso.refl (F.map (R.map u)))) :
    F.map₂Iso (Bicategory.twoFactorNaturalityIso n m) =
      F.mapComp (P.map u) (cY ≫ dY) ≪≫
        sourceSquareIso (τ ≫ σ) u
          (mappedCompositeComponent F τ σ cX dX K L)
          (mappedCompositeComponent F τ σ cY dY K' L')
          (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (R.map u))) ≪≫
        (F.mapComp (cX ≫ dX) (R.map u)).symm := by
  let S := sourceSquareIso τ u K K' (Iso.refl (F.map (P.map u)))
    (Iso.refl (F.map (Q.map u)))
  let T := sourceSquareIso σ u L L' (Iso.refl (F.map (Q.map u)))
    (Iso.refl (F.map (R.map u)))
  let A := mappedCompositeComponent F τ σ cX dX K L
  let B := mappedCompositeComponent F τ σ cY dY K' L'
  have hS : S.hom ≫ K.hom ▷ F.map (Q.map u) =
      F.map (P.map u) ◁ K'.hom ≫ (τ.naturality u).hom := by
    exact framedIso_hom (p := F.map (P.map u)) (q := F.map (Q.map u))
      K K' (τ.naturality u) S
      (sourceSquareIso_reflMaps (P := P.comp F) (Q := Q.comp F) τ u K K')
  have hT : T.hom ≫ L.hom ▷ F.map (R.map u) =
      F.map (Q.map u) ◁ L'.hom ≫ (σ.naturality u).hom := by
    exact framedIso_hom (p := F.map (Q.map u)) (q := F.map (R.map u))
      L L' (σ.naturality u) T
      (sourceSquareIso_reflMaps (P := Q.comp F) (Q := R.comp F) σ u L L')
  have hcongr := Bicategory.twoFactorNaturalityIso_congr K K' L L'
    S (τ.naturality u) T (σ.naturality u) hS hT
  have hmap := F.map_twoFactorNaturalityIso n m
  rw [hn, hm] at hmap
  have hsquare : F.mapSquare (Bicategory.twoFactorNaturalityIso n m) =
      sourceSquareIso (τ ≫ σ) u A B
        (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (R.map u))) := by
    let V := sourceSquareIso (τ ≫ σ) u A B
      (Iso.refl (F.map (P.map u))) (Iso.refl (F.map (R.map u)))
    let W := whiskerRightIso A (F.map (R.map u))
    have hV : V.hom ≫ W.hom =
        F.map (P.map u) ◁ B.hom ≫ ((τ ≫ σ).naturality u).hom := by
      exact framedIso_hom (p := F.map (P.map u)) (q := F.map (R.map u))
        A B ((τ ≫ σ).naturality u) V
        (sourceSquareIso_reflMaps (P := P.comp F) (Q := R.comp F) (τ ≫ σ) u A B)
    let M := F.mapSquare (Bicategory.twoFactorNaturalityIso n m)
    let N := Bicategory.twoFactorNaturalityIso S T
    let O := Bicategory.twoFactorNaturalityIso (τ.naturality u) (σ.naturality u)
    have hMapIso : M ≪≫ whiskerRightIso (F.mapComp cX dX) (F.map (R.map u)) =
        whiskerLeftIso (F.map (P.map u)) (F.mapComp cY dY) ≪≫ N :=
      Iso.ext hmap
    have hConIso : N ≪≫
        whiskerRightIso (Bicategory.twoFactorComparisonIso K L) (F.map (R.map u)) =
      whiskerLeftIso (F.map (P.map u)) (Bicategory.twoFactorComparisonIso K' L') ≪≫ O :=
      Iso.ext hcongr
    have hPaste := framedIso_comp (p := F.map (P.map u)) (q := F.map (R.map u))
      (F.mapComp cX dX) (F.mapComp cY dY)
      (Bicategory.twoFactorComparisonIso K L) (Bicategory.twoFactorComparisonIso K' L')
      M N O hMapIso hConIso
    have hA : A = F.mapComp cX dX ≪≫ Bicategory.twoFactorComparisonIso K L := rfl
    have hB : B = F.mapComp cY dY ≪≫ Bicategory.twoFactorComparisonIso K' L' := rfl
    have hO : O = (τ ≫ σ).naturality u := (vcomp_naturality_iso τ σ u).symm
    rw [← hA, ← hB, hO] at hPaste
    have hVWhole : V ≪≫ W = whiskerLeftIso (F.map (P.map u)) B ≪≫
        (τ ≫ σ).naturality u := Iso.ext hV
    have hWhole : M ≪≫ W = V ≪≫ W := hPaste.trans hVWhole.symm
    apply Iso.ext
    exact (Iso.homToEquiv W).injective (congrArg Iso.hom hWhole)
  rw [← hsquare]
  exact (iso_bookends_cancel (F.mapComp (P.map u) (cY ≫ dY))
    (F.map₂Iso (Bicategory.twoFactorNaturalityIso n m))
    (F.mapComp (cX ≫ dX) (R.map u))).symm

/-- The exact equality of two source components is the same actual two-factor comparison Iso. -/
theorem componentPair_eqToIso {a b c : E} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (ep : p = p') (eq : q = q') :
    eqToIso (congrArg₂ (fun f g => f ≫ g) ep eq) =
      Bicategory.twoFactorComparisonIso (eqToIso ep) (eqToIso eq) := by
  cases ep
  cases eq
  apply Iso.ext
  simp only [eqToIso_refl, Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- The exact two component retypings cancel together through the actual two-factor source comparison. -/
theorem componentPair_retyping {a b c : E}
    {p p' p'' : a ⟶ b} {q q' q'' : b ⟶ c}
    (K : p ≅ p') (L : q ≅ q') (ep : p'' = p') (eq : q'' = q') :
    Bicategory.twoFactorComparisonIso (K ≪≫ (eqToIso ep).symm) (L ≪≫ (eqToIso eq).symm) ≪≫
        eqToIso (congrArg₂ (fun f g => f ≫ g) ep eq) =
      Bicategory.twoFactorComparisonIso K L := by
  rw [componentPair_eqToIso]
  apply Iso.ext
  change Bicategory.twoFactorComparisonHom (K.hom ≫ (eqToIso ep).inv)
      (L.hom ≫ (eqToIso eq).inv) ≫
      Bicategory.twoFactorComparisonHom (eqToIso ep).hom (eqToIso eq).hom =
    Bicategory.twoFactorComparisonHom K.hom L.hom
  rw [Bicategory.twoFactorComparisonHom_vcomp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

#print axioms mapped_composite_naturality

end CategoryTheory.Pseudofunctor.StrongTrans
