/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Unit
import MathlibExt.CategoryTheory.Bicategory.UnitPastingWord
import MathlibExt.CategoryTheory.Bicategory.UnitWordFrame
import MathlibExt.CategoryTheory.Bicategory.AssociativeUnitActions
import MathlibExt.CategoryTheory.Bicategory.AdjunctionTriangleWords
import MathlibExt.CategoryTheory.Bicategory.NormalizedIdentityTriangles
import MathlibExt.CategoryTheory.Bicategory.IdentityNormalizationComparison
import MathlibExt.CategoryTheory.Bicategory.NormalizedIdentityTriangleComparisons
import MathlibExt.CategoryTheory.Bicategory.NormalizedIdentityTriangleRetype
import MathlibExt.CategoryTheory.Bicategory.TriangleEdgeComparisonTransfer
import MathlibExt.CategoryTheory.Bicategory.Functor.Unit
import MathlibExt.CategoryTheory.Bicategory.HomAction
import MathlibExt.CategoryTheory.Bicategory.Pasting.CompositorUnit
import MathlibExt.CategoryTheory.Bicategory.Pasting.SeamCancellation
import MathlibExt.CategoryTheory.Bicategory.Pasting.SevenIso
import MathlibExt.CategoryTheory.Bicategory.TwoSquarePasting
import MathlibExt.CategoryTheory.Bicategory.ThreeSquarePasting
import MathlibExt.CategoryTheory.Iso.CategoryTransport
import MathlibExt.CategoryTheory.Iso.CategoryTransport.Projections
import MathlibExtTest.CategoryTheory.Bicategory.AssociativeUnitActionsProper
import MathlibExtTest.CategoryTheory.Bicategory.HomActionTests

noncomputable section
open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory
namespace MathlibExtTest.Bicategory.UnitPastingCompleteImportIntegrity
universe u v w uC vC wC uE vE
variable {B : Type u} [Bicategory.{w, v} B]

example (X : B) (a : Gurski.UnitBicategory.Carrier) :
    (Gurski.UnitBicategory.normalFunctor X).mapId a = Iso.refl (𝟙 X) :=
  Gurski.UnitBicategory.normalFunctor_mapId X a
example (X : B) {a b c : Gurski.UnitBicategory.Carrier} (f : a ⟶ b) (g : b ⟶ c) :
    (Gurski.UnitBicategory.normalFunctor X).mapComp f g = (ρ_ (𝟙 X)).symm :=
  Gurski.UnitBicategory.normalFunctor_mapComp X f g

example {a b c d : B} (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ a) (s : a ⟶ d)
    (E : p ≫ q ≫ r ≅ 𝟙 a) :
    (α_ p q r ≪≫ E).hom ▷ s ≫ (λ_ s).hom =
      (fourWordSourceFrame p q r s).inv ≫ rightUnitWord p q r s E :=
  rightUnitWord_frame p q r s E
example {a b c d : B} (s : a ⟶ b) (p : b ⟶ c) (q : c ⟶ d) (r : d ⟶ b)
    (E : p ≫ q ≫ r ≅ 𝟙 b) :
    (α_ s p q).hom ▷ r ≫ (α_ s (p ≫ q) r).hom ≫
      s ◁ (α_ p q r ≪≫ E).hom ≫ (ρ_ s).hom =
        (fourWordSourceFrame s p q r).inv ≫ leftUnitWord s p q r E :=
  leftUnitWord_frame s p q r E

example {a0 a1 a2 a3 a4 a5 a6 : B}
    (p : a0 ⟶ a1) (q : a1 ⟶ a2) (r : a2 ⟶ a0) (s : a0 ⟶ a6)
    (t : a2 ⟶ a3) (u : a3 ⟶ a6) (v : a3 ⟶ a4) (w : a4 ⟶ a6)
    (k : a1 ⟶ a5) (l : a5 ⟶ a4) (m : a6 ⟶ a5)
    (E1 : r ≫ s ≅ t ≫ u) (E2 : u ≅ v ≫ w) (E3 : q ≫ t ≫ v ≅ k ≫ l)
    (E4 : p ≫ k ≅ s ≫ m) (E5 : m ≫ l ≫ w ≅ 𝟙 a6) : p ≫ q ≫ r ≫ s ⟶ s :=
  rightUnitPasting p q r s t u v w k l m E1 E2 E3 E4 E5
example {a0 a1 a2 a3 a4 a5 a6 : B}
    (s : a0 ⟶ a1) (p : a1 ⟶ a2) (q : a2 ⟶ a3) (r : a3 ⟶ a1)
    (t : a0 ⟶ a4) (u : a4 ⟶ a2) (v : a0 ⟶ a5) (w : a5 ⟶ a4)
    (k : a5 ⟶ a6) (l : a6 ⟶ a3) (m : a6 ⟶ a0)
    (E1 : s ≫ p ≅ t ≫ u) (E2 : t ≅ v ≫ w) (E3 : w ≫ u ≫ q ≅ k ≫ l)
    (E4 : l ≫ r ≅ m ≫ s) (E5 : v ≫ k ≫ m ≅ 𝟙 a0) : s ≫ p ≫ q ≫ r ⟶ s :=
  leftUnitPasting s p q r t u v w k l m E1 E2 E3 E4 E5

example {d e : B} (T : d ⟶ d) (i : T ≅ 𝟙 d) :
    (AssociativeUnitActions.leftFunctor (e := e) T ≅ 𝟭 (d ⟶ e)) ×
      (AssociativeUnitActions.rightFunctor (e := e) T ≅ 𝟭 (e ⟶ d)) :=
  ⟨AssociativeUnitActions.leftFunctorIso T i, AssociativeUnitActions.rightFunctorIso T i⟩
example {d e : B} (T : d ⟶ d) (i : T ≅ 𝟙 d) {F G : d ⟶ e} (η : F ⟶ G) :
    η ≫ (AssociativeUnitActions.leftCanonical T i G).inv =
      (AssociativeUnitActions.leftCanonical T i F).inv ≫ T ◁ η :=
  (AssociativeUnitActions.leftFunctorIso T i).inv.naturality η
example (a b : B) :
    MonoidalCategory.MonoidalLeftAction (EndMonoidal a) (a ⟶ b) ×
      MonoidalCategory.MonoidalRightAction (EndMonoidal b) (a ⟶ b) :=
  ⟨HomAction.leftAction a b, HomAction.rightAction a b⟩

example {x : B} {f01 f12 f02 g01 g12 g02 : x ⟶ x}
    (i01 : f01 ≅ 𝟙 x) (i12 : f12 ≅ 𝟙 x) (i02 : f02 ≅ 𝟙 x)
    (j01 : g01 ≅ 𝟙 x) (j12 : g12 ≅ 𝟙 x) (j02 : g02 ≅ 𝟙 x) :
    (whiskerRightIso (NormalizedIdentityTriangles.comparison i01 j01) f12 ≪≫
      whiskerLeftIso g01 (NormalizedIdentityTriangles.comparison i12 j12)) ≪≫
        NormalizedIdentityTriangles.triangle j01 j12 j02 =
      NormalizedIdentityTriangles.triangle i01 i12 i02 ≪≫
        NormalizedIdentityTriangles.comparison i02 j02 :=
  NormalizedIdentityTriangles.triangle_comparison i01 i12 i02 j01 j12 j02
example {x : B} {f01 f12 f02 g01 g12 g02 : x ⟶ x}
    (h01 : f01 = g01) (h12 : f12 = g12) (h02 : f02 = g02) (t : g01 ≫ g12 ≅ g02) :
    HEq (NormalizedIdentityTriangles.retypeTriangle h01 h12 h02 t) t :=
  NormalizedIdentityTriangles.retypeTriangle_heq h01 h12 h02 t
example {x y z : B} {f01 g01 : x ⟶ y} {f12 g12 : y ⟶ z} {f02 g02 : x ⟶ z}
    (c01 : f01 ≅ g01) (c12 : f12 ≅ g12) (c02 : f02 ≅ g02) (t : f01 ≫ f12 ≅ f02) :
    (whiskerRightIso c01 f12 ≪≫ whiskerLeftIso g01 c12) ≪≫
      TriangleEdgeComparisonTransfer.triangle c01 c12 c02 t = t ≪≫ c02 := by
  apply Iso.ext
  simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    using TriangleEdgeComparisonTransfer.comparison c01 c12 c02 t

section Squares
variable {x0 x1 x2 x3 y0 y1 y2 y3 : B}
  (v0 : x0 ⟶ y0) (v1 : x1 ⟶ y1) (v2 : x2 ⟶ y2) (v3 : x3 ⟶ y3)
  (p : x0 ⟶ x1) (q : x1 ⟶ x2) (r : x2 ⟶ x3)
  (p1 : y0 ⟶ y1) (q1 : y1 ⟶ y2) (r1 : y2 ⟶ y3)
  (s1 : v0 ≫ p1 ⟶ p ≫ v1) (s2 : v1 ≫ q1 ⟶ q ≫ v2) (s3 : v2 ≫ r1 ⟶ r ≫ v3)
example : (α_ v0 p1 q1).inv ≫ s1 ▷ q1 ≫ (α_ p v1 q1).hom ≫ p ◁ s2 ≫ (α_ p q v2).inv =
    𝟙 (v0 ≫ p1 ≫ q1) ⊗≫ s1 ▷ q1 ⊗≫ p ◁ s2 ⊗≫ 𝟙 ((p ≫ q) ≫ v2) :=
  TwoSquarePasting.rightAssociated v0 v1 v2 p q p1 q1 s1 s2
example : (α_ v0 p1 (q1 ≫ r1)).inv ≫ s1 ▷ (q1 ≫ r1) ≫ (α_ p v1 (q1 ≫ r1)).hom ≫
    p ◁ ((α_ v1 q1 r1).inv ≫ s2 ▷ r1 ≫ (α_ q v2 r1).hom ≫
      q ◁ s3 ≫ (α_ q r v3).inv) ≫ (α_ p (q ≫ r) v3).inv =
    𝟙 (v0 ≫ p1 ≫ q1 ≫ r1) ⊗≫ s1 ▷ (q1 ≫ r1) ⊗≫ p ◁ (s2 ▷ r1) ⊗≫
      (p ≫ q) ◁ s3 ⊗≫ 𝟙 ((p ≫ q ≫ r) ≫ v3) :=
  ThreeSquarePasting.rightAssociated v0 v1 v2 v3 p q r p1 q1 r1 s1 s2 s3
end Squares

example {a0 a1 a2 a3 a4 a5 a6 a7 : B}
    {f1 g1 : a0 ⟶ a1} {f2 g2 : a1 ⟶ a2} {f3 g3 : a2 ⟶ a3} {f4 g4 : a3 ⟶ a4}
    {f5 g5 : a4 ⟶ a5} {f6 g6 : a5 ⟶ a6} {f7 g7 : a6 ⟶ a7}
    (e1 : f1 ≅ g1) (e2 : f2 ≅ g2) (e3 : f3 ≅ g3) (e4 : f4 ≅ g4)
    (e5 : f5 ≅ g5) (e6 : f6 ≅ g6) (e7 : f7 ≅ g7) :
    (((((f1 ≫ f2) ≫ f3) ≫ f4) ≫ f5) ≫ f6) ≫ f7 ≅
      (((((g1 ≫ g2) ≫ g3) ≫ g4) ≫ g5) ≫ g6) ≫ g7 :=
  compSevenIso e1 e2 e3 e4 e5 e6 e7
example {a b c d : B} (p : a ⟶ b) (q : b ⟶ a) (ε : q ≫ p ≅ 𝟙 b)
    {L : b ⟶ c} {U : a ⟶ c} (Ω : U ≅ p ≫ L) (t : c ⟶ d) {V : b ⟶ d} (K : L ≫ t ≅ V) :
    whiskerRightIso ((λ_ L).symm ≪≫ whiskerRightIso ε.symm L ≪≫ α_ q p L ≪≫
      whiskerLeftIso q Ω.symm) t ≪≫ α_ q U t ≪≫
      whiskerLeftIso q (whiskerRightIso Ω t ≪≫ α_ p L t ≪≫ whiskerLeftIso p K) ≪≫
      (α_ q p V).symm ≪≫ whiskerRightIso ε V ≪≫ λ_ V = K :=
  counit_seam_cancel p q ε Ω t K

example {C : Type uC} [Bicategory.{wC, vC} C] (G : OplaxFunctor B C)
    {b0 b1 : B} (m : b0 ⟶ b0) (h : b0 ⟶ b1) (k : m ⟶ 𝟙 b0)
    {z : C} (t : G.obj b1 ⟶ z) :
    (G.mapComp m h ▷ t) ≫ (α_ (G.map m) (G.map h) t).hom ≫
      ((G.map₂ k ≫ G.mapId b0) ▷ (G.map h ≫ t)) ≫ (λ_ (G.map h ≫ t)).hom =
      G.map₂ ((k ▷ h) ≫ (λ_ h).hom) ▷ t :=
  OplaxFunctor.mapComp_leftUnitor_cap_whisker G m h k t

example {C D : Type uE} {cC : Category.{vE} C} {cD : Category.{vE} D}
    {X Y Z : C} {X1 Y1 Z1 : D} (hC : C = D) (hc : HEq cC cD)
    (hX : HEq X X1) (hY : HEq Y Y1) (hZ : HEq Z Z1)
    {I : @Iso C cC X Y} {J : @Iso C cC Y Z}
    {K : @Iso D cD X1 Y1} {L : @Iso D cD Y1 Z1} (hI : HEq I K) (hJ : HEq J L) :
    HEq (@Iso.trans C cC X Y Z I J) (@Iso.trans D cD X1 Y1 Z1 K L) ∧
      HEq (@Iso.symm C cC X Y I) (@Iso.symm D cD X1 Y1 K) :=
  ⟨heq_iso_trans_categories hC hc hX hY hZ hI hJ, heq_iso_symm_categories hC hc hX hY hI⟩
example {C D : Type uE} {cC : Category.{vE} C} {cD : Category.{vE} D}
    {X Y : C} {X1 Y1 : D} (hC : C = D) (hc : HEq cC cD)
    (hX : HEq X X1) (hY : HEq Y Y1) {I : @Iso C cC X Y} {J : @Iso D cD X1 Y1}
    (hI : HEq I J) : HEq I.hom J.hom ∧ HEq I.inv J.inv :=
  ⟨heq_iso_hom_categories hC hc hX hY hI, heq_iso_inv_categories hC hc hX hY hI⟩

end MathlibExtTest.Bicategory.UnitPastingCompleteImportIntegrity
#check @CategoryTheory.OplaxFunctor.mapComp_leftUnitor_cap_whisker
#check @CategoryTheory.PrelaxFunctor.tensorUnitImages_absorption
#check @CategoryTheory.Pseudofunctor.copyHom_compositor_unit_word
#print axioms CategoryTheory.Bicategory.rightUnitWord_frame
#print axioms CategoryTheory.Bicategory.NormalizedIdentityTriangles.triangle_comparison
#print axioms CategoryTheory.Pseudofunctor.copyHom_compositor_unit_word
