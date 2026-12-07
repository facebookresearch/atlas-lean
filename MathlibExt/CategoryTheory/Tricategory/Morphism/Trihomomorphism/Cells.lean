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

public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Data

/-!
# Trihomomorphisms — cells

Gurski *An algebraic theory of tricategories*, Definition 3.3.1 item 1c.

`TrihomData` together with invertible modifications `ω`, `γ`, `δ`.
Each modification is a family of invertible 3-cells with naturality
square, as in `TricategoryCells` for `π μ λ ρ`.

The two axioms completing Definition 3.3.1 are in
`Morphism/Trihomomorphism/Axioms`, assembling the full `Trihomomorphism`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

namespace Tricategory

namespace TrihomData

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  (F : TrihomData S T) {a b c d : S}

/-- `F.map₂ (𝟙 f) ≅ 𝟙 (F.map₁ f)`, unit constraint of the hom pseudofunctor. -/
abbrev mapId₂ (f : a ⟶ b) : F.map₂ (𝟙 f) ≅ 𝟙 (F.map₁ f) := (F.homPf a b).mapId f

/-- Naturality of `χ` whiskered on the left. -/
def chiNatWhiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ⟶ g') :
    (F.map₁ f ◁ₜ F.map₂ θ) ≫ F.chiApp f g' ≅ F.chiApp f g ≫ F.map₂ (f ◁ₜ θ) :=
  whiskerRightIso (comp'.map₂Iso ((F.mapId₂ f).symm.prod (Iso.refl (F.map₂ θ)))) _ ≪≫
    F.chiNat (𝟙 f) θ

/-- Naturality of `χ` whiskered on the right. -/
def chiNatWhiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (F.map₂ η ▷ₜ F.map₁ g) ≫ F.chiApp f' g ≅ F.chiApp f g ≫ F.map₂ (η ▷ₜ g) :=
  whiskerRightIso (comp'.map₂Iso ((Iso.refl (F.map₂ η)).prod (F.mapId₂ g).symm)) _ ≪≫
    F.chiNat η (𝟙 g)

/-- `F` applied to a naturality square, with hom pseudofunctor composition constraints. -/
def mapSquare {x y z w : a ⟶ b} {p : x ⟶ y} {q : y ⟶ w} {p' : x ⟶ z} {q' : z ⟶ w}
    (s : p ≫ q ≅ p' ≫ q') : F.map₂ p ≫ F.map₂ q ≅ F.map₂ p' ≫ F.map₂ q' :=
  ((F.homPf a b).mapComp p q).symm ≪≫ (F.homPf a b).map₂Iso s ≪≫ (F.homPf a b).mapComp p' q'

/-- Naturality of right unitor in hom direction, needed for `δ`. -/
def rUnitNat {f f' : a ⟶ b} (u : f ⟶ f') : (u ▷ₜ 𝟙 b) ≫ rUnit₂ f' ≅ rUnit₂ f ≫ u :=
  TricategoryData.rightUnitor.hom.naturality u

/-- Slide a 2-cell past identity, as unitor pair. -/
def slideIota {m n : a ⟶ b} (ι' : m ⟶ n) : 𝟙 m ≫ ι' ≅ ι' ≫ 𝟙 n :=
  (λ_ ι') ≪≫ (ρ_ ι').symm

variable {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}

/-- Naturality 3-cell of `omegaSrc`. -/
def omegaSrcNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ≫ F.omegaSrc f' g' h' ⟶
      F.omegaSrc f g h ≫ F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  𝟙 _ ⊗≫
    (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃)).hom ▷
      (F.chiApp (f' ≫ g') h' ≫ F.map₂ (α_ₜ f' g' h')) ⊗≫
    (F.chiApp f g ▷ₜ F.map₁ h) ◁
      ((F.chiNat (u₁ ⊗ₜ u₂) u₃).hom ▷ F.map₂ (α_ₜ f' g' h')) ⊗≫
    ((F.chiApp f g ▷ₜ F.map₁ h) ≫ F.chiApp (f ≫ g) h) ◁
      (F.mapSquare (assocNat u₁ u₂ u₃)).hom ⊗≫ 𝟙 _

/-- Naturality 3-cell of `omegaTgt`. -/
def omegaTgtNat (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ≫ F.omegaTgt f' g' h' ⟶
      F.omegaTgt f g h ≫ F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  𝟙 _ ⊗≫
    (assocNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)).hom ▷
      ((F.map₁ f' ◁ₜ F.chiApp g' h') ≫ F.chiApp f' (g' ≫ h')) ⊗≫
    α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h) ◁
      ((squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃)).hom ▷ F.chiApp f' (g' ≫ h')) ⊗≫
    (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h) ≫ (F.map₁ f ◁ₜ F.chiApp g h)) ◁
      (F.chiNat u₁ (u₂ ⊗ₜ u₃)).hom ⊗≫ 𝟙 _

/-- Naturality 3-cell of `gammaSrc`. -/
def gammaSrcNat (u : f ⟶ f') :
    (𝟙 (F.obj a) ◁ₜ F.map₂ u) ≫ F.gammaSrc f' ⟶ F.gammaSrc f ≫ F.map₂ u :=
  𝟙 _ ⊗≫
    (squareTensorRight (slideIota (F.iotaApp a)) (F.map₂ u)).hom ▷
      (F.chiApp (𝟙 a) f' ≫ F.map₂ (lUnit₂ f')) ⊗≫
    (F.iotaApp a ▷ₜ F.map₁ f) ◁
      ((F.chiNatWhiskerLeft (𝟙 a) u).hom ▷ F.map₂ (lUnit₂ f')) ⊗≫
    ((F.iotaApp a ▷ₜ F.map₁ f) ≫ F.chiApp (𝟙 a) f) ◁
      (F.mapSquare (lUnitNat u)).hom ⊗≫ 𝟙 _

/-- Naturality 3-cell of `gammaTgt`. -/
def gammaTgtNat (u : f ⟶ f') :
    (𝟙 (F.obj a) ◁ₜ F.map₂ u) ≫ F.gammaTgt f' ⟶ F.gammaTgt f ≫ F.map₂ u :=
  (lUnitNat (F.map₂ u)).hom

/-- Interchange of 2-cell with `ι` in second slot. -/
def iotaInterchange {x y : F.obj a ⟶ F.obj b} (η : x ⟶ y) :
    (η ▷ₜ 𝟙 (F.obj b)) ≫ (y ◁ₜ F.iotaApp b) ≅ (x ◁ₜ F.iotaApp b) ≫ (η ▷ₜ F.map₁ (𝟙 b)) :=
  (squareTensorRight (slideIota η) (F.iotaApp b)).symm

/-- Naturality 3-cell of `deltaSrc`. -/
def deltaSrcNat (u : f ⟶ f') :
    F.map₂ u ≫ F.deltaSrc f' ⟶ F.deltaSrc f ≫ F.map₂ (u ▷ₜ 𝟙 b) :=
  (F.mapSquare (rUnitInvNat u)).hom

/-- Naturality 3-cell of `deltaTgt`. -/
def deltaTgtNat (u : f ⟶ f') :
    F.map₂ u ≫ F.deltaTgt f' ⟶ F.deltaTgt f ≫ F.map₂ (u ▷ₜ 𝟙 b) :=
  𝟙 _ ⊗≫
    (rUnitInvNat (F.map₂ u)).hom ▷
      ((F.map₁ f' ◁ₜ F.iotaApp b) ≫ F.chiApp f' (𝟙 b)) ⊗≫
    rUnit₂Inv (F.map₁ f) ◁
      ((F.iotaInterchange (F.map₂ u)).hom ▷ F.chiApp f' (𝟙 b)) ⊗≫
    (rUnit₂Inv (F.map₁ f) ≫ (F.map₁ f ◁ₜ F.iotaApp b)) ◁
      (F.chiNatWhiskerRight u (𝟙 b)).hom ⊗≫ 𝟙 _

/-- The left-unit source naturality pasting, packaged as an isomorphism from
trihomomorphism data. -/
def gammaSrcNatIso (H : TrihomData S T) {a b : S}
    {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (H.obj a) ◁ₜ H.map₂ u) ≫ H.gammaSrc f' ≅
      H.gammaSrc f ≫ H.map₂ u :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (TrihomData.slideIota (H.iotaApp a)) (H.map₂ u))
    (Bicategory.twoFactorNaturalityIso
      (H.chiNatWhiskerLeft (𝟙 a) u)
      (H.mapSquare (lUnitNat u)))

/-- The hom of the left-unit source pasting is its recorded naturality 3-cell. -/
lemma gammaSrcNatIso_hom (H : TrihomData S T) {a b : S}
    {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaSrcNatIso H u).hom = H.gammaSrcNat u := by
  unfold gammaSrcNatIso TrihomData.gammaSrcNat
  simp only [Bicategory.twoFactorNaturalityIso,
    Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, bicategoricalComp,
    BicategoricalCoherence.refl_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Category.assoc, Category.id_comp, Category.comp_id,
    Bicategory.whiskerLeft_comp]
  bicategory

/-- `F.omegaSrcNat` at Iso level, with its three semantic factors visible. -/
def omegaSrcNatIso (F : TrihomData S T)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ≫ F.omegaSrc f' g' h' ≅
      F.omegaSrc f g h ≫ F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃))
    (Bicategory.twoFactorNaturalityIso
      (F.chiNat (u₁ ⊗ₜ u₂) u₃)
      (F.mapSquare (assocNat u₁ u₂ u₃)))

/-- The hom of `omegaSrcNatIso` is the underlying omega-source naturality
cell. -/
lemma omegaSrcNatIso_hom (F : TrihomData S T)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaSrcNatIso F u₁ u₂ u₃).hom = F.omegaSrcNat u₁ u₂ u₃ := by
  unfold omegaSrcNatIso TrihomData.omegaSrcNat
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Category.assoc, Category.id_comp, Category.comp_id,
    Bicategory.whiskerLeft_comp]
  bicategory

/-- `F.omegaTgtNat` at Iso level, with its three semantic factors visible. -/
def omegaTgtNatIso (F : TrihomData S T)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ≫ F.omegaTgt f' g' h' ≅
      F.omegaTgt f g h ≫ F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  Bicategory.twoFactorNaturalityIso
    (assocNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃))
    (Bicategory.twoFactorNaturalityIso
      (squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃))
      (F.chiNat u₁ (u₂ ⊗ₜ u₃)))

/-- The hom of `omegaTgtNatIso` is the underlying omega-target naturality
cell. -/
lemma omegaTgtNatIso_hom (F : TrihomData S T)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaTgtNatIso F u₁ u₂ u₃).hom = F.omegaTgtNat u₁ u₂ u₃ := by
  unfold omegaTgtNatIso TrihomData.omegaTgtNat
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.assoc_iso, BicategoricalCoherence.assoc'_iso,
    BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    Category.assoc, Category.id_comp, Category.comp_id,
    Bicategory.whiskerLeft_comp]
  bicategory

/-- The right-unit target naturality pasting as a right-nested isomorphism. -/
def deltaTgtNatIso (F : TrihomData S T)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    F.map₂ u ≫ F.deltaTgt f' ≅ F.deltaTgt f ≫ F.map₂ (u ▷ₜ 𝟙 b) :=
  Bicategory.twoFactorNaturalityIso (rUnitInvNat (F.map₂ u))
    (Bicategory.twoFactorNaturalityIso
      (F.iotaInterchange (F.map₂ u))
      (F.chiNatWhiskerRight u (𝟙 b)))

/-- The hom of the right-unit target pasting is its recorded naturality 3-cell. -/
lemma deltaTgtNatIso_hom (F : TrihomData S T)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaTgtNatIso F u).hom = F.deltaTgtNat u := by
  unfold deltaTgtNatIso TrihomData.deltaTgtNat
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
  bicategory

end TrihomData

/-- Gurski Definition 3.3.1 item 1c: `TrihomData` with invertible modifications `ω γ δ`. -/
structure TrihomCells (S : Type u₁) [TricategoryData.{x₁, w₁, v₁, u₁} S]
    (T : Type u₂) [TricategoryData.{x₂, w₂, v₂, u₂} T]
    extends TrihomData S T where
  /-- Associativity comparison. -/
  omega {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    toTrihomData.omegaSrc f g h ≅ toTrihomData.omegaTgt f g h
  /-- `ω` modification naturality. -/
  omega_naturality {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
      (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((toTrihomData.map₂ u₁ ⊗ₜ toTrihomData.map₂ u₂) ⊗ₜ toTrihomData.map₂ u₃) ◁
        (omega f' g' h').hom ≫ toTrihomData.omegaTgtNat u₁ u₂ u₃ =
      toTrihomData.omegaSrcNat u₁ u₂ u₃ ≫
        (omega f g h).hom ▷ toTrihomData.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))
  /-- Left unit comparison. -/
  gamma {a b : S} (f : a ⟶ b) : toTrihomData.gammaSrc f ≅ toTrihomData.gammaTgt f
  /-- `γ` modification naturality. -/
  gamma_naturality {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (toTrihomData.obj a) ◁ₜ toTrihomData.map₂ u) ◁ (gamma f').hom ≫
        toTrihomData.gammaTgtNat u =
      toTrihomData.gammaSrcNat u ≫ (gamma f).hom ▷ toTrihomData.map₂ u
  /-- Right unit comparison, oriented with inverse right unitor. -/
  delta {a b : S} (f : a ⟶ b) : toTrihomData.deltaSrc f ≅ toTrihomData.deltaTgt f
  /-- `δ` modification naturality. -/
  delta_naturality {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    toTrihomData.map₂ u ◁ (delta f').hom ≫ toTrihomData.deltaTgtNat u =
      toTrihomData.deltaSrcNat u ≫ (delta f).hom ▷ toTrihomData.map₂ (u ▷ₜ 𝟙 b)

end Tricategory

end CategoryTheory
