/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactPostcompositionConnecting
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FaithfulExactTargetDimension

/-!
# Composition of exact targets in ordinary right derivation

For exact additive functors G and H, the canonical comparison for G ⋙ H agrees
with the comparison for H after the comparison for G. The agreement includes
the source and target functor associators, both comparison inverses, and the
original degree-zero units.

The same two comparisons transport every ordinary right-derived connecting
map. Their two-step square agrees with transport through G ⋙ H. The proof uses
the canonical cycle and homology comparisons on the same injective resolution.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE uA vA

namespace CategoryTheory.ShortComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : E ⥤ A) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The cycle comparison for two exact target functors is the composite of
their individual cycle comparisons, with the first one mapped by H. -/
theorem mapCyclesIso_comp_hom_of_exact (S : ShortComplex D) :
    (S.mapCyclesIso (G ⋙ H)).hom =
      ((S.map G).mapCyclesIso H).hom ≫ H.map (S.mapCyclesIso G).hom := by
  apply (cancel_mono ((G ⋙ H).map S.iCycles)).mp
  calc
    _ = (S.map (G ⋙ H)).iCycles :=
      mapCyclesIso_hom_iCycles (S := S) (F := G ⋙ H)
    _ = ((S.map G).mapCyclesIso H).hom ≫ H.map (S.map G).iCycles :=
      (mapCyclesIso_hom_iCycles (S := S.map G) (F := H)).symm
    _ = ((S.map G).mapCyclesIso H).hom ≫
        H.map ((S.mapCyclesIso G).hom ≫ G.map S.iCycles) := by
      rw [mapCyclesIso_hom_iCycles (S := S) (F := G)]
    _ = _ := by rw [H.map_comp, Category.assoc]

/-- The canonical homology comparison for G ⋙ H equals the homology comparison
for H followed by H applied to the homology comparison for G. -/
theorem mapHomologyIso_comp_hom_of_exact (S : ShortComplex D) :
    (S.mapHomologyIso (G ⋙ H)).hom =
      ((S.map G).mapHomologyIso H).hom ≫ H.map (S.mapHomologyIso G).hom := by
  apply (cancel_epi (S.map (G ⋙ H)).homologyπ).mp
  calc
    _ = (S.mapCyclesIso (G ⋙ H)).hom ≫ (G ⋙ H).map S.homologyπ :=
      homologyπ_comp_mapHomologyIso_hom S (G ⋙ H)
    _ = (((S.map G).mapCyclesIso H).hom ≫ H.map (S.mapCyclesIso G).hom) ≫
        H.map (G.map S.homologyπ) := by
      rw [mapCyclesIso_comp_hom_of_exact G H S]
    _ = ((S.map G).mapCyclesIso H).hom ≫
        H.map ((S.mapCyclesIso G).hom ≫ G.map S.homologyπ) := by
      rw [H.map_comp, Category.assoc]
    _ = ((S.map G).mapCyclesIso H).hom ≫
        H.map ((S.map G).homologyπ ≫ (S.mapHomologyIso G).hom) := by
      rw [homologyπ_comp_mapHomologyIso_hom S G]
    _ = _ := by
      rw [H.map_comp, ← Category.assoc,
        ← homologyπ_comp_mapHomologyIso_hom (S.map G) H, Category.assoc]

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {A : Type uA} [Category.{vA} A] [Abelian A]
  (F : C ⥤ D) [F.Additive]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : E ⥤ A) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- At every degree and object, the direct exact-target comparison equals the
comparison for H followed by H of the comparison for G. -/
@[reassoc]
theorem rightDerivedCompIso_comp_hom_app (n : ℕ) (X : C) :
    (F.rightDerivedCompIso (G ⋙ H) n).hom.app X =
      ((F ⋙ G).rightDerivedCompIso H n).hom.app X ≫
        H.map ((F.rightDerivedCompIso G n).hom.app X) := by
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let KG := (G.mapHomologicalComplex (.up ℕ)).obj K
  let a := I.isoRightDerivedObj F n
  let b := I.isoRightDerivedObj (F ⋙ G) n
  let c := I.isoRightDerivedObj ((F ⋙ G) ⋙ H) n
  let eG := (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n G).app K
  let eH := (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n H).app KG
  let eGH := (HomologicalComplex.mapHomologyFunctorIso (c := .up ℕ) n (G ⋙ H)).app K
  have he : eGH.hom = eH.hom ≫ H.map eG.hom :=
    ShortComplex.mapHomologyIso_comp_hom_of_exact G H (K.sc n)
  have hd : (F.rightDerivedCompIso (G ⋙ H) n).hom.app X =
      c.hom ≫ eGH.hom ≫ H.map (G.map a.inv) :=
    rightDerivedCompIso_hom_app F (G ⋙ H) n X
  have hh : ((F ⋙ G).rightDerivedCompIso H n).hom.app X =
      c.hom ≫ eH.hom ≫ H.map b.inv :=
    rightDerivedCompIso_hom_app (F ⋙ G) H n X
  have hg : (F.rightDerivedCompIso G n).hom.app X =
      b.hom ≫ eG.hom ≫ G.map a.inv :=
    rightDerivedCompIso_hom_app F G n X
  have hb : H.map b.inv ≫ H.map b.hom ≫ H.map eG.hom ≫ H.map (G.map a.inv) =
      H.map eG.hom ≫ H.map (G.map a.inv) :=
    (H.mapIso b).inv_hom_id_assoc _
  calc
    _ = c.hom ≫ eH.hom ≫ H.map eG.hom ≫ H.map (G.map a.inv) := by
      rw [hd, he, Category.assoc]
    _ = _ := by
      rw [hh, hg]
      simp only [Functor.map_comp, Category.assoc]
      exact (congrArg (fun f => c.hom ≫ eH.hom ≫ f) hb).symm

/-- The direct and two-step postcomposition isomorphisms agree with the native
source and target associators. -/
theorem rightDerivedCompIso_comp_associator (n : ℕ) :
    rightDerivedIsoOfNatIso (Functor.associator F G H) n ≪≫
        F.rightDerivedCompIso (G ⋙ H) n =
      (F ⋙ G).rightDerivedCompIso H n ≪≫
        Functor.isoWhiskerRight (F.rightDerivedCompIso G n) H ≪≫
        Functor.associator (F.rightDerived n) G H := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  change (NatTrans.rightDerived (Functor.associator F G H).hom n).app X ≫
      (F.rightDerivedCompIso (G ⋙ H) n).hom.app X =
    ((F ⋙ G).rightDerivedCompIso H n).hom.app X ≫
      H.map ((F.rightDerivedCompIso G n).hom.app X) ≫
      (Functor.associator (F.rightDerived n) G H).hom.app X
  have hs : (Functor.associator F G H).hom = 𝟙 ((F ⋙ G) ⋙ H) := by
    ext Y
    rfl
  have ht : (Functor.associator (F.rightDerived n) G H).hom.app X = 𝟙 _ := rfl
  rw [hs, NatTrans.rightDerived_id, NatTrans.id_app, ht, Category.id_comp, Category.comp_id]
  exact rightDerivedCompIso_comp_hom_app F G H n X

/-- The inverse direct comparison agrees with the two inverse comparisons in
reverse order, including both functor associators. -/
theorem rightDerivedCompIso_comp_inv_app (n : ℕ) (X : C) :
    (F.rightDerivedCompIso (G ⋙ H) n).inv.app X ≫
        (NatTrans.rightDerived (Functor.associator F G H).inv n).app X =
      (Functor.associator (F.rightDerived n) G H).inv.app X ≫
        H.map ((F.rightDerivedCompIso G n).inv.app X) ≫
        ((F ⋙ G).rightDerivedCompIso H n).inv.app X := by
  have h := congrArg
    (fun e : (((F ⋙ G) ⋙ H).rightDerived n) ≅ ((F.rightDerived n) ⋙ G ⋙ H) =>
      e.inv.app X) (rightDerivedCompIso_comp_associator F G H n)
  exact h

/-- The two exact-target comparisons carry the original degree-zero unit of
the composite functor to H applied to G applied to the original unit of F. -/
@[reassoc]
theorem toRightDerivedZero_comp_two_rightDerivedCompIso_hom_app (X : C) :
    ((F ⋙ G) ⋙ H).toRightDerivedZero.app X ≫
        ((F ⋙ G).rightDerivedCompIso H 0).hom.app X ≫
        H.map ((F.rightDerivedCompIso G 0).hom.app X) =
      H.map (G.map (F.toRightDerivedZero.app X)) := by
  rw [← rightDerivedCompIso_comp_hom_app F G H 0 X]
  exact toRightDerivedZero_comp_rightDerivedCompIso_hom_app F (G ⋙ H) X

/-- Applying the original connecting square first to G and then to H gives
the two-step connecting square with the original boundary of F. -/
@[reassoc]
theorem rightDerivedCompIso_two_targets_connecting_app (n : ℕ)
    (S : ShortComplex.ShortExactSequences C) :
    (((F ⋙ G).rightDerivedCompIso H n).hom.app S.obj.X₃ ≫
        H.map ((F.rightDerivedCompIso G n).hom.app S.obj.X₃)) ≫
        H.map (G.map ((Functor.rightDerivedConnecting F n).app S)) =
      (Functor.rightDerivedConnecting ((F ⋙ G) ⋙ H) n).app S ≫
        (((F ⋙ G).rightDerivedCompIso H (n + 1)).hom.app S.obj.X₁ ≫
          H.map ((F.rightDerivedCompIso G (n + 1)).hom.app S.obj.X₁)) := by
  let d := (Functor.rightDerivedConnecting F n).app S
  let dG := (Functor.rightDerivedConnecting (F ⋙ G) n).app S
  let dGH := (Functor.rightDerivedConnecting ((F ⋙ G) ⋙ H) n).app S
  let a₃ := (F.rightDerivedCompIso G n).hom.app S.obj.X₃
  let a₁ := (F.rightDerivedCompIso G (n + 1)).hom.app S.obj.X₁
  let b₃ := ((F ⋙ G).rightDerivedCompIso H n).hom.app S.obj.X₃
  let b₁ := ((F ⋙ G).rightDerivedCompIso H (n + 1)).hom.app S.obj.X₁
  have hG : a₃ ≫ G.map d = dG ≫ a₁ :=
    rightDerivedCompIso_hom_connecting_app F G n S
  have hH : b₃ ≫ H.map dG = dGH ≫ b₁ :=
    rightDerivedCompIso_hom_connecting_app (F ⋙ G) H n S
  have hm : H.map a₃ ≫ H.map (G.map d) = H.map dG ≫ H.map a₁ :=
    (H.map_comp a₃ (G.map d)).symm.trans
      ((congrArg H.map hG).trans (H.map_comp dG a₁))
  have sb : CommSq b₃ dGH (H.map dG) b₁ := ⟨hH⟩
  have sa : CommSq (H.map a₃) (H.map dG) (H.map (G.map d)) (H.map a₁) := ⟨hm⟩
  exact (sb.horiz_comp sa).w

/-- Coherence identifies the two-step connecting square with the comparison
for G ⋙ H while retaining the original two endpoint comparison maps. -/
@[reassoc]
theorem rightDerivedCompIso_comp_connecting_app (n : ℕ)
    (S : ShortComplex.ShortExactSequences C) :
    (F.rightDerivedCompIso (G ⋙ H) n).hom.app S.obj.X₃ ≫
        H.map (G.map ((Functor.rightDerivedConnecting F n).app S)) =
      (Functor.rightDerivedConnecting ((F ⋙ G) ⋙ H) n).app S ≫
        ((F ⋙ G).rightDerivedCompIso H (n + 1)).hom.app S.obj.X₁ ≫
        H.map ((F.rightDerivedCompIso G (n + 1)).hom.app S.obj.X₁) := by
  rw [rightDerivedCompIso_comp_hom_app F G H n S.obj.X₃]
  exact rightDerivedCompIso_two_targets_connecting_app F G H n S

end CategoryTheory.Functor
