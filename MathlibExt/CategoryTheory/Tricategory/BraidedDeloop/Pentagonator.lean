/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.BraidedDeloop.Data
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.HComp

/-!
# Braided delooping pentagonator component

For an ordinary braided monoidal category `C`, this module provides the
pentagonator component isomorphism required by `TricategoryCells`,
conventionally `Pentagonator.pentagonator : pentSrc f g h i ≅ pentTgt f g h i`,
with exact endpoint types and orientation read from pinned
`Tricategory.Basic`. It uses
`BraidedDeloop.Data` and works against the canonical inferred
`TricategoryData (BraidedDeloop C)` instance, reducing the associator
endpoints via `assoc₂_eq` and then giving the genuine canonical monoidal
pentagon comparison. The
braiding bearing tensorator from `BraidedDeloop.Basic` is preserved; no
cell of `C` is collapsed by a subsingleton assumption.

The general public characteristic bridge `pentagonator_iso_heq` records the
whole-Iso comparison for arbitrary identity-end 1-cells, for cross-module reuse
for whiskered pentagonator components.

Nonclaim: this module provides the component and its modification
naturality. It does not provide a `TricategoryCells` instance,
unit modifications, final axioms,
or a `Tricategory` instance; those remain for later layers.
-/

@[expose] public section

namespace CategoryTheory
namespace BraidedDeloop
namespace Pentagonator

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]

open Category MonoidalCategory TricategoryData TricategoryStruct Bicategory

/-- Pentagonator component for the braided delooping. -/
@[no_expose]
def pentagonator (a b c d e : BraidedDeloop C) (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (i : d ⟶ e) :
    TricategoryData.pentSrc f g h i ≅ TricategoryData.pentTgt f g h i := by
  simp only [TricategoryData.pentSrc, TricategoryData.pentTgt,
    BraidedDeloop.assoc₂_eq,
    TricategoryStruct.whiskerLeft₂, TricategoryStruct.whiskerRight₂]
  have hIdf : (𝟙 f : f ⟶ f) = (𝟙_ C : C) := rfl
  have hIdi : (𝟙 i : i ⟶ i) = (𝟙_ C : C) := rfl
  rw [hIdf, hIdi]
  have hComp' : ∀ {p q r : BraidedDeloop C},
      TricategoryStruct.comp' (a := p) (b := q) (c := r) =
        CategoryTheory.braidedComp C := fun {p q r} => rfl
  rw [hComp']
  simp only [CategoryTheory.braidedComp_map]
  exact MonoidalCategory.tensorIso (MonoidalCategory.leftUnitor (𝟙_ C : C))
    ((MonoidalCategory.tensorIso (Iso.refl _)
      (MonoidalCategory.leftUnitor (𝟙_ C : C))).trans
      (MonoidalCategory.leftUnitor (𝟙_ C : C)))

/-- Public whole-Iso bridge for the pentagonator component at arbitrary
identity-end 1-cells.

Orientation: from `pentagonator C e e e e e f g h i` to the
collapsed `tensorIso`/`leftUnitor` Iso already reconstructed privately as `PIso`
inside `pentagonator_naturality`.

The comparison applies to shifted single-composite factors
(`pentagonator 𝟙 (𝟙 ≫ 𝟙) 𝟙 𝟙`, `pentagonator 𝟙 𝟙 𝟙 (𝟙 ≫ 𝟙)`, and right-side
mirrors) as well as the five-identity case.

The hom projection follows from `heq_iso_hom` with the corresponding endpoint
equalities. -/
public theorem pentagonator_iso_heq (e : BraidedDeloop C)
    (f g h i : e ⟶ e) :
    HEq (pentagonator C e e e e e f g h i)
      (MonoidalCategory.tensorIso (MonoidalCategory.leftUnitor (𝟙_ C : C))
        ((MonoidalCategory.tensorIso (Iso.refl (𝟙_ C : C))
          (MonoidalCategory.leftUnitor (𝟙_ C : C))).trans
          (MonoidalCategory.leftUnitor (𝟙_ C : C)))) := by
  unfold pentagonator Eq.mpr
  dsimp only
  apply eqRec_heq_iff.mpr
  rfl

private theorem tensor₂_eq {a b c : BraidedDeloop C} {p p' : a ⟶ b} {q q' : b ⟶ c}
    (α : p ⟶ p') (β : q ⟶ q') :
    TricategoryStruct.tensor₂ α β = α ⊗ β := by
  change (CategoryTheory.braidedComp C).map (α, β) = _
  rw [CategoryTheory.braidedComp_map]

/-- Pentagonator modification naturality for the braided delooping.

Whole-side heterogeneous transport uses the local
`hTgtEq` / `hSrcEq` aggregate decompositions below: the complete
theorem sides are transported from original to ambient-`C` form
(`cleanTgt` / `cleanSrc` / `cleanLHS` / `cleanRHS` below) via whole-pasting
`HEq`s (never converting the aggregates first with `eq_of_heq`, never rewriting
an associator leaf), using `leftAdjointSquare_hcomp_heq_iso` /
`leftAdjointSquare_hcomp₃_heq_iso` plus `assocNat_heq` and
`squareTensorRight_heq'` / `squareTensorLeft_heq'`, stripping only outer
`eqToHom` sandwiches via `eqToHom_comp_heq` / `comp_eqToHom_heq`; only the
homogeneous cast-free `cleanLHS = cleanRHS` is closed by narrow unfolding plus
`monoidal_coherence`. -/
public theorem pentagonator_naturality {a b c d e : BraidedDeloop C}
    {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d} {i i' : d ⟶ e}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    Bicategory.whiskerLeft
        (TricategoryStruct.tensor₂
          (TricategoryStruct.tensor₂
            (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄)
        (pentagonator C a b c d e f' g' h' i').hom ≫
      TricategoryData.pentTgtNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄ =
    TricategoryData.pentSrcNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄ ≫
      Bicategory.whiskerRight
        (pentagonator C a b c d e f g h i).hom
        (TricategoryStruct.tensor₂ u₁
          (TricategoryStruct.tensor₂ u₂
            (TricategoryStruct.tensor₂ u₃ u₄))) := by
  have hSub : Subsingleton (BraidedDeloop C) :=
    ⟨fun x y => by cases (x : Unit); cases (y : Unit); rfl⟩
  have ha : a = e := @Subsingleton.elim _ hSub _ _
  have hb : b = e := @Subsingleton.elim _ hSub _ _
  have hc : c = e := @Subsingleton.elim _ hSub _ _
  have hd : d = e := @Subsingleton.elim _ hSub _ _
  subst a
  subst b
  subst c
  subst d
  have hHomSub : Subsingleton (e ⟶ e) :=
    ⟨fun x y => by cases x; cases y; rfl⟩
  have hf : f = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  have hf' : f' = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  have hg : g = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  have hg' : g' = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  have hh : h = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  have hh' : h' = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  have hi : i = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  have hi' : i' = (𝟙 e : e ⟶ e) := @Subsingleton.elim _ hHomSub _ _
  subst f
  subst f'
  subst g
  subst g'
  subst h
  subst h'
  subst i
  subst i'
  -- Ambient tensor words and comparison in `C`.
  -- `I`/`P` live purely in `C`; `u₁..u₄` are preserved as 2-cells (objects of `C`).
  let I : C := (𝟙_ C : C)
  let O : C := ((u₁ ⊗ u₂) ⊗ u₃) ⊗ u₄
  let M1 : C := (u₁ ⊗ u₂) ⊗ (u₃ ⊗ u₄)
  let R : C := u₁ ⊗ (u₂ ⊗ (u₃ ⊗ u₄))
  let T : C := I ⊗ I
  let S : C := (I ⊗ I) ⊗ (I ⊗ (I ⊗ I))
  let K1 : C := I ⊗ (I ⊗ I)
  let X012 : C := (u₁ ⊗ u₂) ⊗ u₃
  let R012 : C := u₁ ⊗ (u₂ ⊗ u₃)
  let X234 : C := (u₂ ⊗ u₃) ⊗ u₄
  let R234 : C := u₂ ⊗ (u₃ ⊗ u₄)
  let Xmid : C := R012 ⊗ u₄
  let Ymid : C := u₁ ⊗ X234
  let P : S ⟶ T :=
    (MonoidalCategory.tensorIso (MonoidalCategory.leftUnitor I)
      ((MonoidalCategory.tensorIso (Iso.refl I)
        (MonoidalCategory.leftUnitor I)).trans
        (MonoidalCategory.leftUnitor I))).hom
  let A012 : ((((u₁ ⊗ u₂) ⊗ u₃) ⊗ I) ≅ (I ⊗ (u₁ ⊗ (u₂ ⊗ u₃)))) :=
    MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ u₃) ≪≫
    MonoidalCategory.associator u₁ u₂ u₃ ≪≫
    (MonoidalCategory.leftUnitor (u₁ ⊗ (u₂ ⊗ u₃))).symm
  let A234 : ((((u₂ ⊗ u₃) ⊗ u₄) ⊗ I) ≅ (I ⊗ (u₂ ⊗ (u₃ ⊗ u₄)))) :=
    MonoidalCategory.rightUnitor ((u₂ ⊗ u₃) ⊗ u₄) ≪≫
    MonoidalCategory.associator u₂ u₃ u₄ ≪≫
    (MonoidalCategory.leftUnitor (u₂ ⊗ (u₃ ⊗ u₄))).symm
  let Amid : ((((u₁ ⊗ (u₂ ⊗ u₃)) ⊗ u₄) ⊗ I) ≅
      (I ⊗ (u₁ ⊗ ((u₂ ⊗ u₃) ⊗ u₄)))) :=
    MonoidalCategory.rightUnitor ((u₁ ⊗ (u₂ ⊗ u₃)) ⊗ u₄) ≪≫
    MonoidalCategory.associator u₁ (u₂ ⊗ u₃) u₄ ≪≫
    (MonoidalCategory.leftUnitor (u₁ ⊗ ((u₂ ⊗ u₃) ⊗ u₄))).symm
  let cleanSqR : (O ⊗ T) ⟶ (T ⊗ Xmid) :=
    (CategoryTheory.middleFourIso C X012 I u₄ I).inv ≫
    (A012.hom ⊗ₘ ((MonoidalCategory.rightUnitor u₄).hom ≫
      (MonoidalCategory.leftUnitor u₄).inv)) ≫
    (CategoryTheory.middleFourIso C I R012 I u₄).hom
  let cleanSqL : (Ymid ⊗ T) ⟶ (T ⊗ R) :=
    (CategoryTheory.middleFourIso C u₁ I X234 I).inv ≫
    (((MonoidalCategory.rightUnitor u₁).hom ≫
      (MonoidalCategory.leftUnitor u₁).inv) ⊗ₘ A234.hom) ≫
    (CategoryTheory.middleFourIso C I u₁ I R234).hom
  let cleanInner : (Xmid ⊗ K1) ⟶ (K1 ⊗ R) :=
    (MonoidalCategory.associator Xmid I T).inv ≫
    (MonoidalCategory.whiskerRight Amid.hom T) ≫
    (MonoidalCategory.associator I Ymid T).hom ≫
    (MonoidalCategory.whiskerLeft I cleanSqL) ≫
    (MonoidalCategory.associator I T R).inv
  let cleanTgt : (O ⊗ T) ⟶ (T ⊗ R) :=
    (MonoidalCategory.associator O I I).inv ≫
    (MonoidalCategory.whiskerRight
      ((MonoidalCategory.rightUnitor O).hom ≫
        (MonoidalCategory.associator (u₁ ⊗ u₂) u₃ u₄).hom ≫
        (MonoidalCategory.leftUnitor M1).inv) I) ≫
    (MonoidalCategory.associator I M1 I).hom ≫
    (MonoidalCategory.whiskerLeft I
      ((MonoidalCategory.rightUnitor ((u₁ ⊗ u₂) ⊗ (u₃ ⊗ u₄))).hom ≫
        (MonoidalCategory.associator u₁ u₂ (u₃ ⊗ u₄)).hom ≫
        (MonoidalCategory.leftUnitor R).inv)) ≫
    (MonoidalCategory.associator I I R).inv
  let cleanSrc : (O ⊗ S) ⟶ (S ⊗ R) :=
    (MonoidalCategory.associator O T K1).inv ≫
    (MonoidalCategory.whiskerRight cleanSqR K1) ≫
    (MonoidalCategory.associator T Xmid K1).hom ≫
    (MonoidalCategory.whiskerLeft T cleanInner) ≫
    (MonoidalCategory.associator T K1 R).inv
  let cleanLHS : (O ⊗ S) ⟶ (T ⊗ R) :=
    (MonoidalCategory.whiskerLeft O P) ≫ cleanTgt
  let cleanRHS : (O ⊗ S) ⟶ (T ⊗ R) :=
    cleanSrc ≫ (MonoidalCategory.whiskerRight P R)
  let T1 : (O ⊗ I) ≅ (I ⊗ M1) :=
    MonoidalCategory.rightUnitor O ≪≫
    MonoidalCategory.associator (u₁ ⊗ u₂) u₃ u₄ ≪≫
    (MonoidalCategory.leftUnitor M1).symm
  let T2 : (M1 ⊗ I) ≅ (I ⊗ R) :=
    MonoidalCategory.rightUnitor M1 ≪≫
    MonoidalCategory.associator u₁ u₂ (u₃ ⊗ u₄) ≪≫
    (MonoidalCategory.leftUnitor R).symm
  -- Decompose the naturality pastings into horizontal composites of squares.
  have hTgtEq : TricategoryData.pentTgtNat (B := BraidedDeloop C)
      u₁ u₂ u₃ u₄ =
      Bicategory.leftAdjointSquare.hcomp
        (TricategoryData.assocNat (B := BraidedDeloop C)
          (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).hom
        (TricategoryData.assocNat (B := BraidedDeloop C)
          u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).hom := by
    dsimp only [TricategoryData.pentTgtNat,
      Bicategory.leftAdjointSquare.hcomp]
    bicategory
  have hSrcEq : TricategoryData.pentSrcNat (B := BraidedDeloop C)
      u₁ u₂ u₃ u₄ =
      Bicategory.leftAdjointSquare.hcomp
        (TricategoryStruct.squareTensorRight
          (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃) u₄).hom
        (Bicategory.leftAdjointSquare.hcomp
          (TricategoryData.assocNat (B := BraidedDeloop C)
            u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).hom
          (TricategoryStruct.squareTensorLeft u₁
            (TricategoryData.assocNat (B := BraidedDeloop C) u₂ u₃ u₄)).hom) := by
    dsimp only [TricategoryData.pentSrcNat,
      Bicategory.leftAdjointSquare.hcomp]
    bicategory
  -- Ambient whole-Iso bridges for the three associator positions.
  have hAssocT1 :=
    BraidedDeloop.assocNat_heq C e e e e _ _ _ _ _ _
      (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄
  have hAssocT2 :=
    BraidedDeloop.assocNat_heq C e e e e _ _ _ _ _ _
      u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)
  have hAssocM :=
    BraidedDeloop.assocNat_heq C e e e e _ _ _ _ _ _
      u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄
  have h12 : TricategoryStruct.tensor₂ u₁ u₂ = u₁ ⊗ u₂ := tensor₂_eq C u₁ u₂
  have h23 : TricategoryStruct.tensor₂ u₂ u₃ = u₂ ⊗ u₃ := tensor₂_eq C u₂ u₃
  have h34 : TricategoryStruct.tensor₂ u₃ u₄ = u₃ ⊗ u₄ := tensor₂_eq C u₃ u₄
  have hAssocT1Clean : HEq
      (TricategoryData.assocNat (B := BraidedDeloop C)
        (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄) T1 :=
    hAssocT1.trans (by cases h12; rfl)
  have hAssocT2Clean : HEq
      (TricategoryData.assocNat (B := BraidedDeloop C)
        u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)) T2 :=
    hAssocT2.trans (by cases h34; rfl)
  have hAssocMClean : HEq
      (TricategoryData.assocNat (B := BraidedDeloop C)
        u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄) Amid :=
    hAssocM.trans (by cases h23; rfl)
  have hAssocR :=
    BraidedDeloop.assocNat_heq C e e e e _ _ _ _ _ _ u₁ u₂ u₃
  have hAssocL :=
    BraidedDeloop.assocNat_heq C e e e e _ _ _ _ _ _ u₂ u₃ u₄
  -- 1-cell endpoint equalities for the hcomp transports (all `assoc₂_eq` at `𝟙 e`).
  have hA1 : TricategoryData.assoc₂ (B := BraidedDeloop C)
      ((𝟙 e) ≫ (𝟙 e)) (𝟙 e) (𝟙 e) = (𝟙_ C : C) :=
    BraidedDeloop.assoc₂_eq C e e e e ((𝟙 e) ≫ (𝟙 e)) (𝟙 e) (𝟙 e)
  have hA2 : TricategoryData.assoc₂ (B := BraidedDeloop C)
      (𝟙 e) (𝟙 e) ((𝟙 e) ≫ (𝟙 e)) = (𝟙_ C : C) :=
    BraidedDeloop.assoc₂_eq C e e e e (𝟙 e) (𝟙 e) ((𝟙 e) ≫ (𝟙 e))
  have hA3 : TricategoryData.assoc₂ (B := BraidedDeloop C)
      (𝟙 e) (𝟙 e) (𝟙 e) = (𝟙_ C : C) :=
    BraidedDeloop.assoc₂_eq C e e e e (𝟙 e) (𝟙 e) (𝟙 e)
  -- Target two-fold hcomp transport to the ambient pair.
  have hHcompTgtEq :=
    Bicategory.leftAdjointSquare_hcomp_heq_iso hA1 hA1 hA2 hA2 _ _ hAssocT1Clean _ _ hAssocT2Clean
  let cleanTgtHcomp : (O ⊗ T) ⟶ (T ⊗ R) :=
    Bicategory.leftAdjointSquare.hcomp
      (B := e ⟶ e)
      (a := 𝟙 e) (b := 𝟙 e) (c := 𝟙 e)
      (d := 𝟙 e) (e := 𝟙 e) (f := 𝟙 e)
      (g := O) (h := M1) (k := R)
      (l₁ := I) (l₂ := I) (l₃ := I) (l₄ := I)
      T1.hom T2.hom
  have hTgtHcompPinned : HEq
      (Bicategory.leftAdjointSquare.hcomp
        (TricategoryData.assocNat (B := BraidedDeloop C)
          (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).hom
        (TricategoryData.assocNat (B := BraidedDeloop C)
          u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).hom)
      cleanTgtHcomp := by
    have hEq := hHcompTgtEq
    have hHEq := (heq_of_eq hEq).trans
      ((CategoryTheory.eqToHom_comp_heq _ _).trans
        (CategoryTheory.comp_eqToHom_heq _ _))
    exact hHEq
  have hTgtCleanEq : cleanTgtHcomp = cleanTgt := by
    unfold cleanTgtHcomp Bicategory.leftAdjointSquare.hcomp
      cleanTgt T1 T2 O M1 R T I
    rfl
  have hTgtHcompHEq : HEq
      (Bicategory.leftAdjointSquare.hcomp
        (TricategoryData.assocNat (B := BraidedDeloop C)
          (TricategoryStruct.tensor₂ u₁ u₂) u₃ u₄).hom
        (TricategoryData.assocNat (B := BraidedDeloop C)
          u₁ u₂ (TricategoryStruct.tensor₂ u₃ u₄)).hom)
      cleanTgt :=
    hTgtHcompPinned.trans (heq_of_eq hTgtCleanEq)
  -- Source square transports (no `squareTensor` retained in final `cleanSrc`).
  have hSqR : HEq
      (TricategoryStruct.squareTensorRight
        (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃) u₄)
      (TricategoryStruct.squareTensorRight A012 u₄) :=
    TricategoryStruct.squareTensorRight_heq' hA3 hA3 _ _ hAssocR u₄
  have hSqL : HEq
      (TricategoryStruct.squareTensorLeft u₁
        (TricategoryData.assocNat (B := BraidedDeloop C) u₂ u₃ u₄))
      (TricategoryStruct.squareTensorLeft u₁ A234) :=
    TricategoryStruct.squareTensorLeft_heq' u₁ hA3 hA3 _ _ hAssocL
  -- Source boundary equalities with exact `hWR/hA010/hWL` order.
  have hA010 : TricategoryData.assoc₂ (B := BraidedDeloop C)
      (𝟙 e) ((𝟙 e) ≫ (𝟙 e)) (𝟙 e) = (𝟙_ C : C) :=
    BraidedDeloop.assoc₂_eq C e e e e
      (𝟙 e) ((𝟙 e) ≫ (𝟙 e)) (𝟙 e)
  have hWR := congrArg
    (fun t => TricategoryStruct.whiskerRight₂
      (B := BraidedDeloop C) t (𝟙 e)) hA3
  have hWL := congrArg
    (fun t => TricategoryStruct.whiskerLeft₂
      (B := BraidedDeloop C) (𝟙 e) t) hA3
  -- Source three-fold hcomp transport to the ambient triple.
  have hHcompSrcEq :=
    Bicategory.leftAdjointSquare_hcomp₃_heq_iso hWR hWR hA010 hA010 hWL hWL
      _ (TricategoryStruct.squareTensorRight A012 u₄) hSqR
      _ Amid hAssocMClean
      _ (TricategoryStruct.squareTensorLeft u₁ A234) hSqL
  -- The tricategorical square homs.
  let sqRhom := (TricategoryStruct.squareTensorRight A012 u₄).hom
  let sqLhom := (TricategoryStruct.squareTensorLeft u₁ A234).hom
  let cleanInnerHcomp : (Xmid ⊗ K1) ⟶ (K1 ⊗ R) :=
    Bicategory.leftAdjointSquare.hcomp
      (B := e ⟶ e)
      (a := 𝟙 e) (b := 𝟙 e) (c := 𝟙 e)
      (d := 𝟙 e) (e := 𝟙 e) (f := 𝟙 e)
      (g := Xmid) (h := Ymid) (k := R)
      (l₁ := I) (l₂ := I) (l₃ := T) (l₄ := T)
      Amid.hom sqLhom
  let cleanSrcHcomp : (O ⊗ S) ⟶ (S ⊗ R) :=
    Bicategory.leftAdjointSquare.hcomp
      (B := e ⟶ e)
      (a := 𝟙 e) (b := 𝟙 e) (c := 𝟙 e)
      (d := 𝟙 e) (e := 𝟙 e) (f := 𝟙 e)
      (g := O) (h := Xmid) (k := R)
      (l₁ := T) (l₂ := T) (l₃ := K1) (l₄ := K1)
      sqRhom cleanInnerHcomp
  have hSrcHcompPinned : HEq
      (Bicategory.leftAdjointSquare.hcomp
        (TricategoryStruct.squareTensorRight
          (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃) u₄).hom
        (Bicategory.leftAdjointSquare.hcomp
          (TricategoryData.assocNat (B := BraidedDeloop C)
            u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).hom
          (TricategoryStruct.squareTensorLeft u₁
            (TricategoryData.assocNat (B := BraidedDeloop C) u₂ u₃ u₄)).hom))
      cleanSrcHcomp := by
    have hHEq := (heq_of_eq hHcompSrcEq).trans
      ((CategoryTheory.eqToHom_comp_heq _ _).trans
        (CategoryTheory.comp_eqToHom_heq _ _))
    exact hHEq
  have hSrcCleanEq : cleanSrcHcomp = cleanSrc := by
    unfold cleanSrcHcomp cleanInnerHcomp sqRhom sqLhom
      Bicategory.leftAdjointSquare.hcomp
      TricategoryStruct.squareTensorRight TricategoryStruct.squareTensorLeft
      cleanSrc cleanSqR cleanInner cleanSqL
      O S T K1 Xmid Ymid X012 R012 X234 R234 A012 A234 Amid
    simp only [CategoryTheory.middleFourIso_hom, CategoryTheory.middleFourIso_inv]
    rfl
  have hSrcHcompHEq : HEq
      (Bicategory.leftAdjointSquare.hcomp
        (TricategoryStruct.squareTensorRight
          (TricategoryData.assocNat (B := BraidedDeloop C) u₁ u₂ u₃) u₄).hom
        (Bicategory.leftAdjointSquare.hcomp
          (TricategoryData.assocNat (B := BraidedDeloop C)
            u₁ (TricategoryStruct.tensor₂ u₂ u₃) u₄).hom
          (TricategoryStruct.squareTensorLeft u₁
            (TricategoryData.assocNat (B := BraidedDeloop C) u₂ u₃ u₄)).hom))
      cleanSrc :=
    hSrcHcompPinned.trans (heq_of_eq hSrcCleanEq)
  -- Whole-side transports from the aggregates to the clean sides.
  have hTgtWhole : HEq
      (TricategoryData.pentTgtNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄)
      cleanTgt :=
    (heq_of_eq hTgtEq).trans hTgtHcompHEq
  have hSrcWhole : HEq
      (TricategoryData.pentSrcNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄)
      cleanSrc :=
    (heq_of_eq hSrcEq).trans hSrcHcompHEq
  -- Outer endpoints and the heterogeneous component comparison.
  have hOuterL : TricategoryStruct.tensor₂
      (TricategoryStruct.tensor₂ (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ = O := by
    simp only [O, tensor₂_eq C]
  have hOuterR : TricategoryStruct.tensor₂ u₁
      (TricategoryStruct.tensor₂ u₂ (TricategoryStruct.tensor₂ u₃ u₄)) = R := by
    simp only [R, tensor₂_eq C]
  have hPentSrcTop : TricategoryData.pentSrc (B := BraidedDeloop C)
      (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e) = S := by
    unfold TricategoryData.pentSrc TricategoryStruct.whiskerLeft₂
      TricategoryStruct.whiskerRight₂
    simp only [BraidedDeloop.assoc₂_eq]
    rfl
  have hPentTgtTop : TricategoryData.pentTgt (B := BraidedDeloop C)
      (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e) = T := by
    unfold TricategoryData.pentTgt
    simp only [BraidedDeloop.assoc₂_eq]
    rfl
  have hPentSrcBot : TricategoryData.pentSrc (B := BraidedDeloop C)
      (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e) = S :=
    hPentSrcTop
  have hPentTgtBot : TricategoryData.pentTgt (B := BraidedDeloop C)
      (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e) = T :=
    hPentTgtTop
  let PIso : S ≅ T :=
    MonoidalCategory.tensorIso (MonoidalCategory.leftUnitor I)
      ((MonoidalCategory.tensorIso (Iso.refl I)
        (MonoidalCategory.leftUnitor I)).trans
        (MonoidalCategory.leftUnitor I))
  have hPentIso : HEq
      (pentagonator C e e e e e (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e)) PIso := by
    unfold pentagonator Eq.mpr
    dsimp only
    apply eqRec_heq_iff.mpr
    rfl
  have hPentHom : HEq
      (pentagonator C e e e e e (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e)).hom P :=
    heq_iso_hom hPentSrcTop hPentTgtTop hPentIso
  have hTargetOut : TricategoryData.pentTgt (B := BraidedDeloop C)
        (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e) ≫
      TricategoryStruct.tensor₂ u₁
        (TricategoryStruct.tensor₂ u₂ (TricategoryStruct.tensor₂ u₃ u₄)) =
      T ⊗ R := by
    rw [hPentTgtBot, hOuterR]
    rfl
  have hSourceIn : TricategoryStruct.tensor₂
        (TricategoryStruct.tensor₂ (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄ ≫
      TricategoryData.pentSrc (B := BraidedDeloop C)
        (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e) = O ⊗ S := by
    rw [hOuterL, hPentSrcTop]
    rfl
  have hWholeL : HEq
      (Bicategory.whiskerLeft
        (TricategoryStruct.tensor₂
          (TricategoryStruct.tensor₂
            (TricategoryStruct.tensor₂ u₁ u₂) u₃) u₄)
        (pentagonator C e e e e e (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e)).hom ≫
        TricategoryData.pentTgtNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄)
      cleanLHS :=
    Bicategory.heq_whiskerLeft_comp
      hOuterL hPentSrcTop hPentTgtTop hTargetOut hPentHom hTgtWhole
  have hWholeR : HEq
      (TricategoryData.pentSrcNat (B := BraidedDeloop C) u₁ u₂ u₃ u₄ ≫
        Bicategory.whiskerRight
          (pentagonator C e e e e e (𝟙 e) (𝟙 e) (𝟙 e) (𝟙 e)).hom
          (TricategoryStruct.tensor₂ u₁
            (TricategoryStruct.tensor₂ u₂
              (TricategoryStruct.tensor₂ u₃ u₄))))
      cleanRHS :=
    Bicategory.heq_comp_whiskerRight
      hPentSrcBot hPentTgtBot hOuterR hSourceIn hSrcWhole hPentHom
  have hCore : cleanLHS = cleanRHS := by
    simp only [cleanLHS, cleanRHS, cleanTgt, cleanSrc, cleanSqR, cleanSqL,
      cleanInner, O, M1, R, T, S, K1, X012, R012, X234, R234, Xmid, Ymid,
      A012, A234, Amid, P, I,
      CategoryTheory.middleFourIso_hom_contains_braiding,
      CategoryTheory.middleFourIso_inv_eq,
      CategoryTheory.braiding_tensorUnit_right,
      CategoryTheory.braiding_inv_tensorUnit_left]
    monoidal_coherence
  exact eq_of_heq (hWholeL.trans ((heq_of_eq hCore).trans hWholeR.symm))

end Pentagonator
end BraidedDeloop
end CategoryTheory
