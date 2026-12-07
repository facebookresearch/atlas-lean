/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Cells
import MathlibExtTest.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraphTests
import MathlibExtTest.CategoryTheory.Tricategory.Morphism.Trihomomorphism.DataTests
import MathlibExtTest.CategoryTheory.Tricategory.Morphism.Trihomomorphism.CellsTests

/-!
# Graph maps, trihomomorphism comparison data, and modification cells

The complete original three test modules are imported above. The general
contracts below retain independent source and target universe towers, the
selected composition and unit equivalences, and the full modification
naturality equations. The two coherence axioms belong to the later Axioms
module.
-/

namespace CategoryTheory.Tricategory.TrihomomorphismDataCellsImportIntegrity

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Tricategory
open TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

#check CategoryTheory.Tricategory.GraphHom
#check CategoryTheory.Tricategory.GraphHom.mk
#check CategoryTheory.Tricategory.GraphHom.id
#check CategoryTheory.Tricategory.GraphHom.comp
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence.mk
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence.isInternalBiequivalence
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence.adjointify
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence.adjointify_hom
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence.adjointify_inv
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence.adjointify_homInv_hom
#check CategoryTheory.TricategoryStruct.SpecifiedBiequivalence.adjointify_invHom_hom
#check CategoryTheory.TricategoryStruct.IsInternalBiequivalence
#check CategoryTheory.TricategoryStruct.IsInternalBiequivalence.exists_specified
#check CategoryTheory.TricategoryStruct.IsInternalBiequivalence.symm
#check CategoryTheory.TricategoryStruct.IsInternallyBiequivalent
#check CategoryTheory.TricategoryStruct.IsInternallyBiequivalent.symm
#check CategoryTheory.TricategoryData.lUnitEquiv
#check CategoryTheory.TricategoryData.rUnitEquiv
#check CategoryTheory.TricategoryData.assocEquiv
#check CategoryTheory.TricategoryData.isEquivalent_whiskerLeft
#check CategoryTheory.TricategoryData.isEquivalent_whiskerRight
#check CategoryTheory.TricategoryData.isInternalBiequivalence_id
#check CategoryTheory.TricategoryData.isInternallyBiequivalent_refl
#check CategoryTheory.Tricategory.IsTriessentiallySurjective
#check CategoryTheory.Tricategory.IsUnderlyingGraphTriequivalenceCriterion
#check CategoryTheory.Tricategory.isUnderlyingGraphTriequivalenceCriterion_iff
#check CategoryTheory.Tricategory.IsUnderlyingGraphTriequivalenceCriterion.mkOfObligations
#check CategoryTheory.Tricategory.isUnderlyingGraphTriequivalenceCriterion_comp_of_surjective
#check CategoryTheory.Tricategory.isTriessentiallySurjective_id
#check CategoryTheory.Tricategory.isUnderlyingGraphTriequivalenceCriterion_id
#check CategoryTheory.Tricategory.chiSrc
#check CategoryTheory.Tricategory.chiTgt
#check CategoryTheory.Tricategory.TrihomData
#check CategoryTheory.Tricategory.TrihomData.mk
#check CategoryTheory.Tricategory.TrihomData.map₁
#check CategoryTheory.Tricategory.TrihomData.map₂
#check CategoryTheory.Tricategory.TrihomData.map₃
#check CategoryTheory.Tricategory.TrihomData.map₃Iso
#check CategoryTheory.Tricategory.TrihomData.mapComp₃
#check CategoryTheory.Tricategory.TrihomData.chiApp
#check CategoryTheory.Tricategory.TrihomData.iotaApp
#check CategoryTheory.Tricategory.TrihomData.chiNat
#check CategoryTheory.Tricategory.TrihomData.chiEquiv
#check CategoryTheory.Tricategory.TrihomData.chiEquiv_hom
#check CategoryTheory.Tricategory.TrihomData.omegaSrc
#check CategoryTheory.Tricategory.TrihomData.omegaTgt
#check CategoryTheory.Tricategory.TrihomData.gammaSrc
#check CategoryTheory.Tricategory.TrihomData.gammaTgt
#check CategoryTheory.Tricategory.TrihomData.deltaSrc
#check CategoryTheory.Tricategory.TrihomData.deltaTgt
#check CategoryTheory.Tricategory.TrihomData.isEquivalent_comp_map
#check CategoryTheory.Tricategory.TrihomData.isEquivalent_mapId
#check CategoryTheory.Tricategory.TrihomData.map_isInternalBiequivalence
#check CategoryTheory.Tricategory.TrihomData.map_isInternallyBiequivalent
#check CategoryTheory.Tricategory.isTriessentiallySurjective_comp
#check CategoryTheory.Tricategory.isUnderlyingGraphTriequivalenceCriterion_comp_of_trihomData
#check CategoryTheory.Tricategory.TrihomData.isUnderlyingGraphTriequivalenceCriterion_comp
#check CategoryTheory.Tricategory.prodMap_id_id
#check CategoryTheory.Tricategory.TrihomData.id
#check CategoryTheory.Tricategory.id_toGraphHom
#check CategoryTheory.Tricategory.isUnderlyingGraphTriequivalenceCriterion_id_comp_id
#check CategoryTheory.Tricategory.TrihomData.mapId₂
#check CategoryTheory.Tricategory.TrihomData.chiNatWhiskerLeft
#check CategoryTheory.Tricategory.TrihomData.chiNatWhiskerRight
#check CategoryTheory.Tricategory.TrihomData.mapSquare
#check CategoryTheory.Tricategory.TrihomData.rUnitNat
#check CategoryTheory.Tricategory.TrihomData.slideIota
#check CategoryTheory.Tricategory.TrihomData.omegaSrcNat
#check CategoryTheory.Tricategory.TrihomData.omegaTgtNat
#check CategoryTheory.Tricategory.TrihomData.gammaSrcNat
#check CategoryTheory.Tricategory.TrihomData.gammaTgtNat
#check CategoryTheory.Tricategory.TrihomData.iotaInterchange
#check CategoryTheory.Tricategory.TrihomData.deltaSrcNat
#check CategoryTheory.Tricategory.TrihomData.deltaTgtNat
#check CategoryTheory.Tricategory.TrihomData.gammaSrcNatIso
#check CategoryTheory.Tricategory.TrihomData.gammaSrcNatIso_hom
#check CategoryTheory.Tricategory.TrihomData.omegaSrcNatIso
#check CategoryTheory.Tricategory.TrihomData.omegaSrcNatIso_hom
#check CategoryTheory.Tricategory.TrihomData.omegaTgtNatIso
#check CategoryTheory.Tricategory.TrihomData.omegaTgtNatIso_hom
#check CategoryTheory.Tricategory.TrihomData.deltaTgtNatIso
#check CategoryTheory.Tricategory.TrihomData.deltaTgtNatIso_hom
#check CategoryTheory.Tricategory.TrihomCells
#check CategoryTheory.Tricategory.TrihomCells.mk
#check CategoryTheory.Tricategory.TrihomCells.omega
#check CategoryTheory.Tricategory.TrihomCells.omega_naturality
#check CategoryTheory.Tricategory.TrihomCells.gamma
#check CategoryTheory.Tricategory.TrihomCells.gamma_naturality
#check CategoryTheory.Tricategory.TrihomCells.delta
#check CategoryTheory.Tricategory.TrihomCells.delta_naturality

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

section Graph

variable {S : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryStruct.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryStruct.{x₃, w₃, v₃, u₃} U]

example (F : GraphHom S T) (G : GraphHom T U) (a : S) :
    (F.comp G).obj a = G.obj (F.obj a) := rfl

example (F : GraphHom S T) (G : GraphHom T U) (a b : S) :
    (F.comp G).homPf a b =
      (F.homPf a b).comp (G.homPf (F.obj a) (F.obj b)) := rfl

example (a b : S) :
    (GraphHom.id (S := S)).homPf a b = Pseudofunctor.id (a ⟶ b) := rfl

example {a b : S} (e : SpecifiedBiequivalence a b) :
    e.adjointify.hom = e.hom := rfl

example {a b : S} (e : SpecifiedBiequivalence a b) :
    e.adjointify.inv = e.inv := rfl

example {a b : S} (e : SpecifiedBiequivalence a b) :
    e.adjointify.homInv.hom = e.homInv.hom := rfl

example {a b : S} (e : SpecifiedBiequivalence a b) :
    e.adjointify.invHom.hom = e.invHom.hom := rfl

example {a b : S} (e : SpecifiedBiequivalence a b) :
    e.adjointify.homInv.unit = e.homInv.unit := rfl

example {a b : S} (e : SpecifiedBiequivalence a b) :
    e.adjointify.invHom.unit = e.invHom.unit := rfl

example {a b : S} (e : SpecifiedBiequivalence a b) :
    IsInternalBiequivalence e.hom := e.isInternalBiequivalence

example {a b : S} {f : a ⟶ b} (h : IsInternalBiequivalence f) :
    ∃ e : SpecifiedBiequivalence a b, e.hom = f := h.exists_specified

example (F : GraphHom S T) :
    IsUnderlyingGraphTriequivalenceCriterion F ↔
      ((∀ a b : S, (F.homPf a b).IsLocallyFull) ∧
        (∀ a b : S, (F.homPf a b).IsLocallyFaithful) ∧
        (∀ a b : S, (F.homPf a b).IsLocallyEssSurj) ∧
        (∀ a b : S, (F.homPf a b).IsBiessentiallySurjective)) ∧
      IsTriessentiallySurjective F :=
  isUnderlyingGraphTriequivalenceCriterion_iff F

example (F : TrihomData S T) {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    (F.chiEquiv f g).hom = F.chiApp f g := rfl

example (F : TrihomData S T) {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    (F.chiEquiv f g).inv =
      ((F.chi a b c).inv.app (f, g) : F.map₁ (f ≫ g) ⟶ F.map₁ f ≫ F.map₁ g) := rfl

example (F : TrihomData S T) {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    (F.chiEquiv f g).unit = Pseudofunctor.modIsoApp (F.chi a b c).unit (f, g) := rfl

example (F : TrihomData S T) {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    (F.chiEquiv f g).counit = Pseudofunctor.modIsoApp (F.chi a b c).counit (f, g) := rfl

example (F : TrihomData S T) (a b c : S) :
    Bicategory.Equivalence (chiSrc F.obj F.homPf a b c) (chiTgt F.obj F.homPf a b c) :=
  F.chi a b c

example (F : TrihomData S T) (a b c : S) :
    𝟙 (chiSrc F.obj F.homPf a b c) ≅ (F.chi a b c).hom ≫ (F.chi a b c).inv :=
  (F.chi a b c).unit

example (F : TrihomData S T) (a b c : S) :
    (F.chi a b c).inv ≫ (F.chi a b c).hom ≅ 𝟙 (chiTgt F.obj F.homPf a b c) :=
  (F.chi a b c).counit

example (F : TrihomData S T) (a : S) :
    𝟙 (𝟙 (F.obj a)) ≅ (F.iota a).hom ≫ (F.iota a).inv :=
  (F.iota a).unit

example (F : TrihomData S T) (a : S) :
    (F.iota a).inv ≫ (F.iota a).hom ≅ 𝟙 (F.map₁ (𝟙 a)) :=
  (F.iota a).counit

example (F : TrihomData S T) {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    F.chiNat η θ =
      ((F.chi a b c).hom.naturality (a := (f, g)) (b := (f', g')) (η, θ) :
        (F.map₂ η ⊗ₜ F.map₂ θ) ≫ F.chiApp f' g' ≅ F.chiApp f g ≫ F.map₂ (η ⊗ₜ θ)) :=
  rfl

example : (TrihomData.id S).toGraphHom = GraphHom.id (S := S) :=
  CategoryTheory.Tricategory.id_toGraphHom S

end Graph

section Data

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]
  (F : TrihomData S T)

example {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) :
    F.map₃ Γ = (F.homPf a b).map₂ Γ := rfl

example {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (s : η ≅ θ) :
    F.map₃Iso s = (F.homPf a b).map₂Iso s := rfl

example {a b : S} {x y z w : a ⟶ b} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    F.mapComp₃ p q r = (F.homPf a b).mapComp p (q ≫ r) ≪≫
      whiskerLeftIso (F.map₂ p) ((F.homPf a b).mapComp q r) := rfl

example {a b : S} {x y z w : a ⟶ b} {p : x ⟶ y} {q : y ⟶ w}
    {p' : x ⟶ z} {q' : z ⟶ w} (s : p ≫ q ≅ p' ≫ q') :
    F.mapSquare s = ((F.homPf a b).mapComp p q).symm ≪≫
      (F.homPf a b).map₂Iso s ≪≫ (F.homPf a b).mapComp p' q' := rfl

example {a b : S} (f : a ⟶ b) :
    F.deltaSrc f = F.map₂ (rUnit₂Inv f) := rfl

example {a b : S} (f : a ⟶ b) :
    F.deltaTgt f =
      rUnit₂Inv (F.map₁ f) ≫ (F.map₁ f ◁ₜ F.iotaApp b) ≫ F.chiApp f (𝟙 b) := rfl

example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (F.gammaSrcNatIso u).hom = F.gammaSrcNat u := F.gammaSrcNatIso_hom u

example {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u : f ⟶ f') (v : g ⟶ g') (w : h ⟶ h') :
    (F.omegaSrcNatIso u v w).hom = F.omegaSrcNat u v w :=
  F.omegaSrcNatIso_hom u v w

example {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u : f ⟶ f') (v : g ⟶ g') (w : h ⟶ h') :
    (F.omegaTgtNatIso u v w).hom = F.omegaTgtNat u v w :=
  F.omegaTgtNatIso_hom u v w

example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (F.deltaTgtNatIso u).hom = F.deltaTgtNat u := F.deltaTgtNatIso_hom u

example {a b : S} {f : a ⟶ b} (hf : IsInternalBiequivalence f) :
    IsInternalBiequivalence (F.map₁ f) := F.map_isInternalBiequivalence hf

example (G : TrihomData T U)
    (hF : IsUnderlyingGraphTriequivalenceCriterion F.toGraphHom)
    (hG : IsUnderlyingGraphTriequivalenceCriterion G.toGraphHom) :
    IsUnderlyingGraphTriequivalenceCriterion (F.toGraphHom.comp G.toGraphHom) :=
  F.isUnderlyingGraphTriequivalenceCriterion_comp G hF hG

end Data

section Cells

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  (C : TrihomCells S T)

example {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (C.omega f g h).hom ≫ (C.omega f g h).inv = 𝟙 (C.omegaSrc f g h) :=
  (C.omega f g h).hom_inv_id

example {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (C.omega f g h).inv ≫ (C.omega f g h).hom = 𝟙 (C.omegaTgt f g h) :=
  (C.omega f g h).inv_hom_id

example {a b : S} (f : a ⟶ b) :
    (C.gamma f).hom ≫ (C.gamma f).inv = 𝟙 (C.gammaSrc f) :=
  (C.gamma f).hom_inv_id

example {a b : S} (f : a ⟶ b) :
    (C.gamma f).inv ≫ (C.gamma f).hom = 𝟙 (C.gammaTgt f) :=
  (C.gamma f).inv_hom_id

example {a b : S} (f : a ⟶ b) :
    (C.delta f).hom ≫ (C.delta f).inv = 𝟙 (C.deltaSrc f) :=
  (C.delta f).hom_inv_id

example {a b : S} (f : a ⟶ b) :
    (C.delta f).inv ≫ (C.delta f).hom = 𝟙 (C.deltaTgt f) :=
  (C.delta f).inv_hom_id

example {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u : f ⟶ f') (v : g ⟶ g') (w : h ⟶ h') :
    ((C.map₂ u ⊗ₜ C.map₂ v) ⊗ₜ C.map₂ w) ◁ (C.omega f' g' h').hom ≫
        C.omegaTgtNat u v w =
      C.omegaSrcNat u v w ≫ (C.omega f g h).hom ▷ C.map₂ (u ⊗ₜ (v ⊗ₜ w)) :=
  C.omega_naturality u v w

example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (C.obj a) ◁ₜ C.map₂ u) ◁ (C.gamma f').hom ≫ C.gammaTgtNat u =
      C.gammaSrcNat u ≫ (C.gamma f).hom ▷ C.map₂ u :=
  C.gamma_naturality u

example {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    C.map₂ u ◁ (C.delta f').hom ≫ C.deltaTgtNat u =
      C.deltaSrcNat u ≫ (C.delta f).hom ▷ C.map₂ (u ▷ₜ 𝟙 b) :=
  C.delta_naturality u

end Cells

end CategoryTheory.Tricategory.TrihomomorphismDataCellsImportIntegrity
