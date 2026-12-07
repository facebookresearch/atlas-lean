/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Equivalence.UnderlyingGraph
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App

/-!
# Trihomomorphisms — data

Gurski *An algebraic theory of tricategories*, Definition 3.3.1.

Data for trihomomorphisms, following Gurski Definition 3.3.1.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

namespace Tricategory

section Chi

variable {S : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryStruct.{x₂, w₂, v₂, u₂} T]

/-- Source of Gurski's `χ`: apply `F` to each factor then compose in `T`.
`⊗' ∘ (F × F)`. -/
abbrev chiSrc (obj : S → T) (homPf : ∀ a b : S, (a ⟶ b) ⥤ᵖ (obj a ⟶ obj b))
    (a b c : S) : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (obj a ⟶ obj c) :=
  (Pseudofunctor.prodMap (homPf a b) (homPf b c)).comp
    (TricategoryStruct.comp' (a := obj a) (b := obj b) (c := obj c))

/-- Target of Gurski's `χ`: compose in `S` then apply `F`. `F ∘ ⊗`. -/
abbrev chiTgt (obj : S → T) (homPf : ∀ a b : S, (a ⟶ b) ⥤ᵖ (obj a ⟶ obj b))
    (a b c : S) : ((a ⟶ b) × (b ⟶ c)) ⥤ᵖ (obj a ⟶ obj c) :=
  (TricategoryStruct.comp' (a := a) (b := b) (c := c)).comp (homPf a c)

end Chi

/-- Gurski Definition 3.3.1, data part.
A map of bicategory-enriched graphs together with composition comparison `χ`
and unit comparison `ι`, both adjoint equivalences. -/
structure TrihomData (S : Type u₁) [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
    (T : Type u₂) [TricategoryStruct.{x₂, w₂, v₂, u₂} T]
    extends Tricategory.GraphHom S T where
  /-- `χ` — composition comparison, adjoint equivalence
  `⊗' ∘ (F × F) ≌ F ∘ ⊗`. -/
  chi : ∀ a b c : S, Bicategory.Equivalence (chiSrc obj homPf a b c) (chiTgt obj homPf a b c)
  /-- `ι` — unit comparison, adjoint equivalence `𝟙_{Fa} ≌ F 𝟙_a`. -/
  iota : ∀ a : S, Bicategory.Equivalence (𝟙 (obj a)) ((homPf a a).obj (𝟙 a))

namespace TrihomData

section Struct

variable {S : Type u₁} [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryStruct.{x₂, w₂, v₂, u₂} T]
  (F : TrihomData S T)

/-- Action on 1-cells. -/
abbrev map₁ {a b : S} (f : a ⟶ b) : F.obj a ⟶ F.obj b := (F.homPf a b).obj f

/-- Action on 2-cells. -/
abbrev map₂ {a b : S} {f g : a ⟶ b} (η : f ⟶ g) : F.map₁ f ⟶ F.map₁ g :=
  (F.homPf a b).map η

/-- Action on 3-cells. -/
abbrev map₃ {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) : F.map₂ η ⟶ F.map₂ θ :=
  (F.homPf a b).map₂ Γ

/-- `F` applied to an iso of 2-cells. -/
def map₃Iso {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (s : η ≅ θ) : F.map₂ η ≅ F.map₂ θ :=
  (F.homPf a b).map₂Iso s

/-- `F` applied to a threefold composite, split by the hom pseudofunctor
composition constraints. -/
def mapComp₃ {a b : S} {x y z w : a ⟶ b} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    F.map₂ (p ≫ q ≫ r) ≅ F.map₂ p ≫ F.map₂ q ≫ F.map₂ r :=
  (F.homPf a b).mapComp p (q ≫ r) ≪≫ whiskerLeftIso (F.map₂ p) ((F.homPf a b).mapComp q r)

/-- Component of `χ` at a composable pair: `F f ≫ F g ⟶ F (f ≫ g)`. -/
abbrev chiApp {a b c : S} (f : a ⟶ b) (g : b ⟶ c) : F.map₁ f ≫ F.map₁ g ⟶ F.map₁ (f ≫ g) :=
  ((F.chi a b c).hom.app (f, g) : _)

/-- Component of `ι`: `𝟙 (F a) ⟶ F (𝟙 a)`. -/
abbrev iotaApp (a : S) : 𝟙 (F.obj a) ⟶ F.map₁ (𝟙 a) := ((F.iota a).hom : _)

/-- Naturality of `χ` as strong transformation. -/
abbrev chiNat {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    (F.map₂ η ⊗ₜ F.map₂ θ) ≫ F.chiApp f' g' ≅ F.chiApp f g ≫ F.map₂ (η ⊗ₜ θ) :=
  ((F.chi a b c).hom.naturality (a := (f, g)) (b := (f', g')) (η, θ) : _)

/-- Component of `χ` as equivalence in hom-bicategory. -/
def chiEquiv {a b c : S} (f : a ⟶ b) (g : b ⟶ c) : (F.map₁ f ≫ F.map₁ g) ≌ F.map₁ (f ≫ g) :=
  Bicategory.Equivalence.appEquiv (F.chi a b c) (f, g)

@[simp] lemma chiEquiv_hom {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    (F.chiEquiv f g).hom = F.chiApp f g := rfl

end Struct

section Data

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  (F : TrihomData S T) {a b c d : S}

/-- Source of `ω`: comparison first, then `F` of associator. -/
abbrev omegaSrc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.map₁ f ≫ F.map₁ g) ≫ F.map₁ h ⟶ F.map₁ (f ≫ (g ≫ h)) :=
  (F.chiApp f g ▷ₜ F.map₁ h) ≫ F.chiApp (f ≫ g) h ≫ F.map₂ (α_ₜ f g h)

/-- Target of `ω`: associator of `T` first, then comparisons. -/
abbrev omegaTgt (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.map₁ f ≫ F.map₁ g) ≫ F.map₁ h ⟶ F.map₁ (f ≫ (g ≫ h)) :=
  α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h) ≫ (F.map₁ f ◁ₜ F.chiApp g h) ≫ F.chiApp f (g ≫ h)

/-- Source of `γ`: `ι`, then `χ`, then `F` of left unitor. -/
abbrev gammaSrc (f : a ⟶ b) : 𝟙 (F.obj a) ≫ F.map₁ f ⟶ F.map₁ f :=
  (F.iotaApp a ▷ₜ F.map₁ f) ≫ F.chiApp (𝟙 a) f ≫ F.map₂ (lUnit₂ f)

/-- Target of `γ`: left unitor of `T`. -/
abbrev gammaTgt (f : a ⟶ b) : 𝟙 (F.obj a) ≫ F.map₁ f ⟶ F.map₁ f := lUnit₂ (F.map₁ f)

/-- Source of `δ`: `F` of inverse right unitor. Gurski orients `δ` with `r•`, not `r`. -/
abbrev deltaSrc (f : a ⟶ b) : F.map₁ f ⟶ F.map₁ (f ≫ 𝟙 b) := F.map₂ (rUnit₂Inv f)

/-- Target of `δ`: inverse right unitor of `T`, then `ι`, then `χ`. -/
abbrev deltaTgt (f : a ⟶ b) : F.map₁ f ⟶ F.map₁ (f ≫ 𝟙 b) :=
  rUnit₂Inv (F.map₁ f) ≫ (F.map₁ f ◁ₜ F.iotaApp b) ≫ F.chiApp f (𝟙 b)

end Data

end TrihomData

namespace TrihomData

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  (F : TrihomData S T)

theorem isEquivalent_comp_map {a b c : S} (f : a ⟶ b) (g : b ⟶ c) {k : a ⟶ c}
    (h : Bicategory.IsEquivalent (f ≫ g) k) :
    Bicategory.IsEquivalent (F.map₁ f ≫ F.map₁ g) (F.map₁ k) :=
  Bicategory.IsEquivalent.trans (⟨F.chiEquiv f g⟩ : Bicategory.IsEquivalent _ _)
    (Pseudofunctor.isEquivalent_map (F.homPf a c) h)

theorem isEquivalent_mapId (a : S) :
    Bicategory.IsEquivalent (F.map₁ (𝟙 a)) (𝟙 (F.obj a)) :=
  Bicategory.IsEquivalent.symm (⟨F.iota a⟩ : Bicategory.IsEquivalent _ _)

theorem map_isInternalBiequivalence {a b : S} {f : a ⟶ b}
    (hf : IsInternalBiequivalence f) : IsInternalBiequivalence (F.map₁ f) := by
  obtain ⟨g, hfg, hgf⟩ := hf
  refine ⟨F.map₁ g, ?_, ?_⟩
  · exact Bicategory.IsEquivalent.trans (F.isEquivalent_comp_map f g hfg)
      (F.isEquivalent_mapId a)
  · exact Bicategory.IsEquivalent.trans (F.isEquivalent_comp_map g f hgf)
      (F.isEquivalent_mapId b)

theorem map_isInternallyBiequivalent {a b : S} (h : IsInternallyBiequivalent a b) :
    IsInternallyBiequivalent (F.obj a) (F.obj b) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨F.map₁ f, F.map_isInternalBiequivalence hf⟩

end TrihomData

section Comp

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

theorem isTriessentiallySurjective_comp {F : GraphHom S T} (G : TrihomData T U)
    (hF : IsTriessentiallySurjective F)
    (hG : IsTriessentiallySurjective G.toGraphHom) :
    IsTriessentiallySurjective (F.comp G.toGraphHom) := by
  intro z
  obtain ⟨y, hy⟩ := hG z
  obtain ⟨a, ha⟩ := hF y
  exact ⟨a, TricategoryData.IsInternallyBiequivalent.trans
    (G.map_isInternallyBiequivalent ha) hy⟩

theorem isUnderlyingGraphTriequivalenceCriterion_comp_of_trihomData
    {F : GraphHom S T} (G : TrihomData T U)
    (hF : IsUnderlyingGraphTriequivalenceCriterion F)
    (hG : IsUnderlyingGraphTriequivalenceCriterion G.toGraphHom) :
    IsUnderlyingGraphTriequivalenceCriterion (F.comp G.toGraphHom) where
  localBiequivalence a b := (hF.localBiequivalence a b).comp (hG.localBiequivalence _ _)
  triessSurj := isTriessentiallySurjective_comp G hF.triessSurj hG.triessSurj

theorem TrihomData.isUnderlyingGraphTriequivalenceCriterion_comp
    (F : TrihomData S T) (G : TrihomData T U)
    (hF : IsUnderlyingGraphTriequivalenceCriterion F.toGraphHom)
    (hG : IsUnderlyingGraphTriequivalenceCriterion G.toGraphHom) :
    IsUnderlyingGraphTriequivalenceCriterion (F.toGraphHom.comp G.toGraphHom) :=
  _root_.CategoryTheory.Tricategory.isUnderlyingGraphTriequivalenceCriterion_comp_of_trihomData
    G hF hG

end Comp

section Identity

variable (S : Type u₁) [TricategoryStruct.{x₁, w₁, v₁, u₁} S]

theorem prodMap_id_id (a b c : S) :
    Pseudofunctor.prodMap (Pseudofunctor.id (a ⟶ b)) (Pseudofunctor.id (b ⟶ c)) =
      Pseudofunctor.id ((a ⟶ b) × (b ⟶ c)) := rfl

/-- Identity trihomomorphism. -/
def TrihomData.id : TrihomData S S where
  obj := _root_.id
  homPf a b := Pseudofunctor.id (a ⟶ b)
  chi a b c := by
    have hsrc : chiSrc (fun x => x) (fun a b => Pseudofunctor.id (a ⟶ b)) a b c =
        TricategoryStruct.comp' (a := a) (b := b) (c := c) := by
      dsimp [chiSrc]
      rw [prodMap_id_id S a b c, Pseudofunctor.id_comp']
    have htgt : chiTgt (fun x => x) (fun a b => Pseudofunctor.id (a ⟶ b)) a b c =
        TricategoryStruct.comp' (a := a) (b := b) (c := c) := by
      dsimp [chiTgt]
      rw [Pseudofunctor.comp_id']
    exact (hsrc.trans htgt.symm) ▸
      Bicategory.Equivalence.id (chiSrc (fun x => x) (fun a b => Pseudofunctor.id (a ⟶ b)) a b c)
  iota a := Bicategory.Equivalence.id (𝟙 a)

@[simp] lemma id_toGraphHom :
    (TrihomData.id S).toGraphHom = Tricategory.GraphHom.id (S := S) := rfl

end Identity

section IdentityTriequiv

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]

theorem isUnderlyingGraphTriequivalenceCriterion_id_comp_id :
    IsUnderlyingGraphTriequivalenceCriterion
      ((TrihomData.id S).toGraphHom.comp (TrihomData.id S).toGraphHom) :=
  (TrihomData.id S).isUnderlyingGraphTriequivalenceCriterion_comp (TrihomData.id S)
    isUnderlyingGraphTriequivalenceCriterion_id
    isUnderlyingGraphTriequivalenceCriterion_id

end IdentityTriequiv

end Tricategory

end CategoryTheory
