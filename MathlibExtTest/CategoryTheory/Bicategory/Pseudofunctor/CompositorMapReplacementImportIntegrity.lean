/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.MapReplacement
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorNaturality
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorTriplePasting
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.HomCompositor
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorFrame
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ObjectUnitInsertion
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ObjectConjugationCoherence
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.UnitImageReadbacks
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.NaturalityInputFrames
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ComponentTransportPasting
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransport
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportCoherence
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportIso
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEqualityComponentReadbacks
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransEqualityComponentReadbacks.Naturality
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.HeterogeneousTriangleTransport
import MathlibExtTest.CategoryTheory.Bicategory.Pseudofunctor.ObjectUnitInsertionIntegrity

/-!
# Complete native consumers of chosen pseudofunctor comparisons

The source and target bicategories have independent universes. The tests
keep the given arrow and component isomorphisms, the original unit and
compositor constraints, complete modification inverses, and arbitrary
two-cells. Source strictness occurs only in the two triple equality tests.
The final two transport tests retain their original coherence antecedents.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.CompositorMapReplacementImportIntegrity

open CategoryTheory Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]

section Replacement

variable (F : A ⥤ᵖ B)
  (m : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
  (I : ∀ {a b : A} (f : a ⟶ b), F.map f ≅ m f)

example : A ⥤ᵖ B := replaceMapViaIso F m I

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    (replaceMapViaIso F m I).map₂ η = (I f).inv ≫ F.map₂ η ≫ (I g).hom := rfl

example (a : A) :
    ((replaceMapViaIso F m I).mapId a).inv = (F.mapId a).inv ≫ (I (𝟙 a)).hom := by
  simp only [replaceMapViaIso_mapId, Iso.trans_inv, Iso.symm_inv] <;> rfl

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((replaceMapViaIso F m I).mapComp f g).inv =
      (whiskerLeftIso (m f) (I g)).inv ≫
        (whiskerRightIso (I f) (F.map g)).inv ≫
          (F.mapComp f g).inv ≫ (I (f ≫ g)).hom := by
  simp only [replaceMapViaIso_mapComp, Iso.trans_inv, Iso.symm_inv, Category.assoc] <;> rfl

example (n : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
    (J : ∀ {a b : A} (f : a ⟶ b), m f ≅ n f)
    {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (replaceMapViaIso F n (fun f => I f ≪≫ J f)).mapComp f g =
      (replaceMapViaIso (replaceMapViaIso F m I) n J).mapComp f g :=
  replaceMapViaIso_mapComp_trans F m I n J f g

example (n : ∀ {a b : A}, (a ⟶ b) → (F.obj a ⟶ F.obj b))
    (J : ∀ {a b : A} (f : a ⟶ b), m f ≅ n f) (a : A) :
    (replaceMapViaIso F n (fun f => I f ≪≫ J f)).mapId a =
      (replaceMapViaIso (replaceMapViaIso F m I) n J).mapId a :=
  replaceMapViaIso_mapId_trans F m I n J a

example {a b c : A} {f f1 : a ⟶ b} {g g1 : b ⟶ c}
    (η : f ⟶ f1) (θ : g ⟶ g1) :
    (replaceMapViaIso F m I).map₂ ((η ▷ g) ≫ (f1 ◁ θ)) ≫
        ((replaceMapViaIso F m I).mapComp f1 g1).hom =
      ((replaceMapViaIso F m I).mapComp f g).hom ≫
        ((replaceMapViaIso F m I).map₂ η ▷ m g) ≫
          (m f1 ◁ (replaceMapViaIso F m I).map₂ θ) :=
  (replaceMapViaIso F m I).mapComp_naturality_both η θ

example {a b : A} (f : a ⟶ b) (c : A) :
    precomp c f ⋙ (replaceMapViaIso F m I).toPrelaxFunctor.mapFunctor a c ≅
      (replaceMapViaIso F m I).toPrelaxFunctor.mapFunctor b c ⋙ precomp (F.obj c) (m f) :=
  (replaceMapViaIso F m I).mapPrecompNatIso f c

example {b c : A} (a : A) (g : b ⟶ c) :
    postcomp a g ⋙ (replaceMapViaIso F m I).toPrelaxFunctor.mapFunctor a c ≅
      (replaceMapViaIso F m I).toPrelaxFunctor.mapFunctor a b ⋙ postcomp (F.obj a) (m g) :=
  (replaceMapViaIso F m I).mapPostcompNatIso a g

example {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    ((replaceMapViaIso F m I).mapPrecompNatIso f c).app g =
      (I (f ≫ g)).symm ≪≫ F.mapComp f g ≪≫
        whiskerRightIso (I f) (F.map g) ≪≫ whiskerLeftIso (m f) (I g) := by
  apply Iso.ext
  exact (replaceMapViaIso F m I).mapPrecompNatIso_hom_app f g

end Replacement

section GenericFrames

variable (F : A ⥤ᵖ B)

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (t : a ⟶ d) (e : (f ≫ g) ≫ h = t) :
    F.map t ≅ (F.map f ≫ F.map g) ≫ F.map h :=
  F.tripleComparisonLeft f g h t e

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (m : a ⟶ c) (t : a ⟶ d) (e : f ≫ g = m) (u : m ≫ h = t) :
    F.mapComp' m h t u ≪≫ whiskerRightIso (F.mapComp' f g m e) (F.map h) =
      F.tripleComparisonLeft f g h t ((congrArg (fun k => k ≫ h) e).trans u) :=
  F.adjustedTripleComparisonLeft_eq f g h m t e u

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (m : b ⟶ d) (t : a ⟶ d) (e : g ≫ h = m) (u : f ≫ m = t) :
    F.mapComp' f m t u ≪≫ whiskerLeftIso (F.map f) (F.mapComp' g h m e) ≪≫
        (α_ (F.map f) (F.map g) (F.map h)).symm =
      F.tripleComparisonRight f g h t ((congrArg (fun k => f ≫ k) e).trans u) :=
  F.adjustedTripleComparisonRight_eq f g h m t e u

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    {s : a ⟶ d} (E : s ≅ (f ≫ g) ≫ h) :
    whiskerRightIso (F.mapComp f g).symm (F.map h) ≪≫
        (F.mapComp (f ≫ g) h).symm ≪≫ F.map₂Iso E.symm =
      α_ (F.map f) (F.map g) (F.map h) ≪≫
        whiskerLeftIso (F.map f) (F.mapComp g h).symm ≪≫
          (F.mapComp f (g ≫ h)).symm ≪≫
            F.map₂Iso ((α_ f g h).symm ≪≫ E.symm) :=
  F.tripleInverseMap_frame f g h E

example {a b : A} (f : a ⟶ b) :
    F.map₂Iso (λ_ f) = leftUnitorImage F f := map2LeftUnitorIso F f

example {a b : A} (f : a ⟶ b) :
    F.map₂ (ρ_ f).inv = (rightUnitorImage F f).inv := map2RightUnitorInv F f

example {F G : A ⥤ᵖ B} (τ : F ⟶ G) {x : A} {e : x ⟶ x} (E : e ≅ 𝟙 x) :
    (τ.naturality e).hom ≫ τ.app x ◁ (G.map₂ E.hom ≫ (G.mapId x).hom) =
      (F.map₂ E.hom ≫ (F.mapId x).hom) ▷ τ.app x ≫
        (λ_ (τ.app x)).hom ≫ (ρ_ (τ.app x)).inv :=
  τ.naturality_identityFrame E

example {F G : A ⥤ᵖ B} (τ : F ⟶ G) {x y z : A}
    (f : x ⟶ y) (g : y ⟶ z) {e : x ⟶ z} (E : e ≅ f ≫ g) :
    (τ.naturality e).hom ≫ τ.app x ◁ (G.map₂ E.hom ≫ (G.mapComp f g).hom) =
      (F.map₂ E.hom ≫ (F.mapComp f g).hom) ▷ τ.app z ≫
        (α_ _ _ _).hom ≫ F.map f ◁ (τ.naturality g).hom ≫
          (α_ _ _ _).inv ≫ (τ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom :=
  τ.naturality_compositionFrame f g E

end GenericFrames

section StrictSource

variable [Bicategory.Strict A] (F : A ⥤ᵖ B)

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (t : a ⟶ d) (eL : (f ≫ g) ≫ h = t) (eR : f ≫ (g ≫ h) = t) :
    F.tripleComparisonLeft f g h t eL = F.tripleComparisonRight f g h t eR :=
  F.tripleComparison_eq f g h t eL eR

example {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (mL : a ⟶ c) (mR : b ⟶ d) (t : a ⟶ d)
    (eL : f ≫ g = mL) (eR : g ≫ h = mR) (uL : mL ≫ h = t) (uR : f ≫ mR = t) :
    F.mapComp' mL h t uL ≪≫ whiskerRightIso (F.mapComp' f g mL eL) (F.map h) =
      F.mapComp' f mR t uR ≪≫ whiskerLeftIso (F.map f) (F.mapComp' g h mR eR) ≪≫
        (α_ (F.map f) (F.map g) (F.map h)).symm :=
  F.adjustedTripleComparison_eq f g h mL mR t eL eR uL uR

end StrictSource

example {a0 a1 a2 b0 b1 b2 : B}
    (f : a0 ⟶ a1) (g : a1 ⟶ a2) (f1 : b0 ⟶ b1) (g1 : b1 ⟶ b2)
    {c0 t0 : a0 ⟶ b0} {c1 t1 : a1 ⟶ b1} {c2 t2 : a2 ⟶ b2}
    (κ0 : c0 ≅ t0) (κ1 : c1 ≅ t1) (κ2 : c2 ≅ t2)
    (N : f ≫ t1 ≅ t0 ≫ f1) (M : g ≫ t2 ≅ t1 ≫ g1) :
    horizontalNaturalityPaste f g f1 g1
      (whiskerLeftIso f κ1 ≪≫ N ≪≫ whiskerRightIso κ0.symm f1)
      (whiskerLeftIso g κ2 ≪≫ M ≪≫ whiskerRightIso κ1.symm g1) =
        whiskerLeftIso (f ≫ g) κ2 ≪≫ horizontalNaturalityPaste f g f1 g1 N M ≪≫
          whiskerRightIso κ0.symm (f1 ≫ g1) :=
  horizontalNaturalityPaste_componentTransport f g f1 g1 κ0 κ1 κ2 N M

section Components

variable {F G : A ⥤ᵖ B} (τ : F ⟶ G)
  (c : ∀ a : A, F.obj a ⟶ G.obj a) (κ : ∀ a, c a ≅ τ.app a)

example : F ⟶ G := StrongTrans.componentTransport τ c κ

example {a b : A} {f g : a ⟶ b} (η : f ⟶ g) :
    F.map₂ η ▷ c b ≫ (StrongTrans.componentTransportNaturality τ c κ g).hom =
      (StrongTrans.componentTransportNaturality τ c κ f).hom ≫ c a ◁ G.map₂ η :=
  StrongTrans.componentTransport_twoCell τ c κ η

example : StrongTrans.componentTransport τ c κ ≅ τ :=
  StrongTrans.componentTransportIso τ c κ

example (a : A) :
    (StrongTrans.componentTransportIso τ c κ).hom.as.app a = (κ a).hom :=
  StrongTrans.componentTransportIso_hom_app τ c κ a

example (a : A) :
    (StrongTrans.componentTransportIso τ c κ).inv.as.app a = (κ a).inv :=
  StrongTrans.componentTransportIso_inv_app τ c κ a

example (e : ∀ a, τ.app a = c a) :
    StrongTrans.equalityComponent τ c e ≅ τ :=
  StrongTrans.equalityComponentIso τ c e

example (e : ∀ a, τ.app a = c a) {a b : A} (f : a ⟶ b) :
    HEq (τ.naturality f) ((StrongTrans.equalityComponent τ c e).naturality f) :=
  StrongTrans.equalityComponent_naturality_heq τ c e f

end Components

section ObjectUnits

variable {x y z t x1 y1 z1 t1 : B}
  (E : y ≌ t) (f : x ⟶ y) (g : y ⟶ z)

example : postcomp x g ≅ postcomp x E.hom ⋙ postcomp x (E.inv ≫ g) :=
  objectUnitInsertionLeftNatIso E g

example : precomp z f ≅ precomp z E.inv ⋙ precomp z (f ≫ E.hom) :=
  objectUnitInsertionRightNatIso E f

example (I : x ≌ x1) (J : y ≌ y1) (K : z ≌ z1) (L : t ≌ t1) (h : z ⟶ t) :
    whiskerLeftIso I.inv (whiskerRightIso (α_ f g h) L.hom) ≪≫
        conjugationComposition I J L f (g ≫ h) ≪≫
          whiskerLeftIso (I.inv ≫ (f ≫ J.hom)) (conjugationComposition J K L g h) =
      conjugationComposition I K L (f ≫ g) h ≪≫
        whiskerRightIso (conjugationComposition I J K f g) (K.inv ≫ (h ≫ L.hom)) ≪≫
          α_ (I.inv ≫ (f ≫ J.hom)) (J.inv ≫ (g ≫ K.hom)) (K.inv ≫ (h ≫ L.hom)) :=
  conjugationComposition_associator I J K L f g h

example (I : x ≌ x1) :
    conjugationRightTriangle I = ρ_ I.inv ≪≫ (λ_ I.inv).symm :=
  conjugationRightTriangle_eq I

example (I : x ≌ x1) :
    conjugationLeftTriangle I = λ_ I.hom ≪≫ (ρ_ I.hom).symm :=
  conjugationLeftTriangle_eq I

example (I : x ≌ x1) (K : z ≌ z1) (p : x ⟶ z) :
    whiskerLeftIso I.inv (whiskerRightIso (λ_ p) K.hom) =
      conjugationComposition I I K (𝟙 x) p ≪≫
        whiskerRightIso (conjugationIdentity I) (I.inv ≫ (p ≫ K.hom)) ≪≫
          λ_ (I.inv ≫ (p ≫ K.hom)) :=
  conjugationComposition_leftUnitor I K p

example (I : x ≌ x1) (K : z ≌ z1) (p : x ⟶ z) :
    whiskerLeftIso I.inv (whiskerRightIso (ρ_ p) K.hom) =
      conjugationComposition I K K p (𝟙 z) ≪≫
        whiskerLeftIso (I.inv ≫ (p ≫ K.hom)) (conjugationIdentity K) ≪≫
          ρ_ (I.inv ≫ (p ≫ K.hom)) :=
  conjugationComposition_rightUnitor I K p

end ObjectUnits

section WholeTriangleRetyping

example {F0 F1 F2 G0 G1 G2 : A ⥤ᵖ B}
    (h0 : G0 = F0) (h1 : G1 = F1) (h2 : G2 = F2)
    {f01 g01 : F0 ⟶ F1} {f12 g12 : F1 ⟶ F2} {f02 g02 : F0 ⟶ F2}
    {f01a g01a : G0 ⟶ G1} {f12a g12a : G1 ⟶ G2} {f02a g02a : G0 ⟶ G2}
    (hf01 : HEq f01a f01) (hf12 : HEq f12a f12) (hf02 : HEq f02a f02)
    (hg01 : HEq g01a g01) (hg12 : HEq g12a g12) (hg02 : HEq g02a g02)
    {c01 : f01 ≅ g01} {c12 : f12 ≅ g12} {c02 : f02 ≅ g02}
    {c01a : f01a ≅ g01a} {c12a : f12a ≅ g12a} {c02a : f02a ≅ g02a}
    {tF : f01 ≫ f12 ≅ f02} {tG : g01 ≫ g12 ≅ g02}
    {tFa : f01a ≫ f12a ≅ f02a} {tGa : g01a ≫ g12a ≅ g02a}
    (hc01 : HEq c01a c01) (hc12 : HEq c12a c12) (hc02 : HEq c02a c02)
    (htF : HEq tFa tF) (htG : HEq tGa tG)
    (h : c01.hom ▷ f12 ≫ g01 ◁ c12.hom ≫ tG.hom = tF.hom ≫ c02.hom) :
    c01a.hom ▷ f12a ≫ g01a ◁ c12a.hom ≫ tGa.hom = tFa.hom ≫ c02a.hom :=
  ScalarTriangleTransport.comparison_of_heq h0 h1 h2
    hf01 hf12 hf02 hg01 hg12 hg02 hc01 hc12 hc02 htF htG h

example {F0 F1 F2 F3 G0 G1 G2 G3 : A ⥤ᵖ B}
    (h0 : G0 = F0) (h1 : G1 = F1) (h2 : G2 = F2) (h3 : G3 = F3)
    {f01 : F0 ⟶ F1} {f12 : F1 ⟶ F2} {f23 : F2 ⟶ F3}
    {f02 : F0 ⟶ F2} {f13 : F1 ⟶ F3} {f03 : F0 ⟶ F3}
    {g01 : G0 ⟶ G1} {g12 : G1 ⟶ G2} {g23 : G2 ⟶ G3}
    {g02 : G0 ⟶ G2} {g13 : G1 ⟶ G3} {g03 : G0 ⟶ G3}
    (hf01 : HEq g01 f01) (hf12 : HEq g12 f12) (hf23 : HEq g23 f23)
    (hf02 : HEq g02 f02) (hf13 : HEq g13 f13) (hf03 : HEq g03 f03)
    {t012 : f01 ≫ f12 ≅ f02} {t123 : f12 ≫ f23 ≅ f13}
    {t013 : f01 ≫ f13 ≅ f03} {t023 : f02 ≫ f23 ≅ f03}
    {u012 : g01 ≫ g12 ≅ g02} {u123 : g12 ≫ g23 ≅ g13}
    {u013 : g01 ≫ g13 ≅ g03} {u023 : g02 ≫ g23 ≅ g03}
    (ht012 : HEq u012 t012) (ht123 : HEq u123 t123)
    (ht013 : HEq u013 t013) (ht023 : HEq u023 t023)
    (h : t012.hom ▷ f23 ≫ t023.hom =
      (α_ f01 f12 f23).hom ≫ f01 ◁ t123.hom ≫ t013.hom) :
    u012.hom ▷ g23 ≫ u023.hom =
      (α_ g01 g12 g23).hom ≫ g01 ◁ u123.hom ≫ u013.hom :=
  ScalarTriangleTransport.tetrahedron_of_heq h0 h1 h2 h3
    hf01 hf12 hf23 hf02 hf13 hf03 ht012 ht123 ht013 ht023 h

end WholeTriangleRetyping

end CategoryTheory.Pseudofunctor.CompositorMapReplacementImportIntegrity

end
