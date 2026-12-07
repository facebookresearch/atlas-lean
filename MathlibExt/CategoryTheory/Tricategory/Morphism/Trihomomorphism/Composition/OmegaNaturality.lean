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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Omega
import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Cells
import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Cells
import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.NaturalityTools
import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp
import MathlibExt.CategoryTheory.Tricategory.Tactic.Coherence

/-!
# Trihomomorphism composition — naturality of the composite `ω`

Gurski *An algebraic theory of tricategories*, Section 4.1 Proposition 4.1.1.

Naturality of the composite associativity modification `ω^{G∘F}`.
For `K = comp F G`, the source pasting `K.omegaSrcNat` factors through the
shared stage `compOmegaExpand` to the factored middle
`omegaPrefixSrc ≫ G.map₂ (F.omegaSrc)`, the middle stage `compOmegaMiddle`
converts via `F.omega` and `G.omega` to `omegaPrefixTgt ≫ tail`, and
`compOmegaCollapse` closes to `K.omegaTgtNat`.
Each stage reuses `compOmegaExpand/Middle/Collapse`, `comp_chiNat`,
`comp_mapSquare`, two/three-factor naturality, `chiNat`, `mapSquare`,
and the `F`/`G` omega naturalities.
Only the public `compOmega_naturality` below is exposed.
-/

namespace CategoryTheory.Tricategory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData TricategoryCells
open TrihomData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

namespace TrihomCells

universe wB vB uB wC vC uC

private lemma map₂Iso_inv'
    {B : Type uB} {C : Type uC}
    [Bicategory.{wB, vB} B] [Bicategory.{wC, vC} C]
    (K : Pseudofunctor B C) {x y : B} {f g : x ⟶ y} (e : f ≅ g) :
    (K.map₂Iso e).inv = K.map₂ e.inv := rfl

/-- The typed composite-`χ` pasting is the raw two-factor `G`-pasting,
up to its composite-spelled endpoints. -/
private lemma compChiNatPasting_heq (F : TrihomData S T) (G : TrihomData T U)
    {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    HEq (TrihomData.compChiNatPasting F G η θ)
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ η) (F.map₂ θ))
        (G.mapSquare (F.chiNat η θ))) := by
  unfold TrihomData.compChiNatPasting
  let n := Bicategory.twoFactorNaturalityIso
    (G.chiNat (F.map₂ η) (F.map₂ θ))
    (G.mapSquare (F.chiNat η θ))
  let Y := (G.map₂ (F.map₂ η) ⊗ₜ G.map₂ (F.map₂ θ)) ≫
    G.chiApp (F.map₁ f') (F.map₁ g') ≫ G.map₂ (F.chiApp f' g')
  let Y' := ((TrihomData.comp F G).map₂ η ⊗ₜ (TrihomData.comp F G).map₂ θ) ≫
    (TrihomData.comp F G).chiApp f' g'
  let Z := (G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g)) ≫
    G.map₂ (F.map₂ (η ⊗ₜ θ))
  let Z' := (TrihomData.comp F G).chiApp f g ≫
    (TrihomData.comp F G).map₂ (η ⊗ₜ θ)
  have hY : Y = Y' := by
    dsimp only [Y, Y']
    rw [TrihomData.comp_chiApp]
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z']
    rw [TrihomData.comp_chiApp]
    rfl
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  set_option backward.isDefEq.respectTransparency false in
    change HEq (cast hType n) n
  exact cast_heq _ _

/-- `G.mapSquare` applied to `F.omega_naturality`. -/
private lemma mapSquare_omega_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (G.mapSquare (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃)).hom ≫
        ((G.map₃Iso (F.omega f g h)).hom ▷ G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ◁
          (G.map₃Iso (F.omega f' g' h')).hom) ≫
        (G.mapSquare (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃)).hom := by
  have hF : (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃).hom ≫
      ((F.omega f g h).hom ▷ F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) =
      (((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ◁
        (F.omega f' g' h').hom) ≫ (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃).hom := by
    rw [TrihomData.omegaSrcNatIso_hom, TrihomData.omegaTgtNatIso_hom]
    exact (F.omega_naturality u₁ u₂ u₃).symm
  change ((G.homPf (F.obj a) (F.obj d)).mapSquare
        (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃)).hom ≫
        ((((G.homPf (F.obj a) (F.obj d)).map₂Iso (F.omega f g h)).hom ▷
          (G.homPf (F.obj a) (F.obj d)).map (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))))) =
      (((G.homPf (F.obj a) (F.obj d)).map
            ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ◁
          ((G.homPf (F.obj a) (F.obj d)).map₂Iso (F.omega f' g' h')).hom) ≫
        ((G.homPf (F.obj a) (F.obj d)).mapSquare
          (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃)).hom)
  exact (G.homPf (F.obj a) (F.obj d)).mapSquare_hom_congr
    (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃)
    (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃)
    (F.omega f g h) (F.omega f' g' h') hF

/-- Naturality of the `G`-prefix `omegaPrefixSrc`, via `χ^G` sides. -/
private def omegaPrefixSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        omegaPrefixSrc F G f' g' h' ≅
      omegaPrefixSrc F G f g h ≫
        G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
    (G.chiNat (F.map₂ u₁ ⊗ₜ F.map₂ u₂) (F.map₂ u₃))

/-- Naturality of the `G`-prefix `omegaPrefixTgt`, via associator and `χ^G`. -/
private def omegaPrefixTgtNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        omegaPrefixTgt F G f' g' h' ≅
      omegaPrefixTgt F G f g h ≫
        G.map₂ (F.map₂ u₁ ⊗ₜ (F.map₂ u₂ ⊗ₜ F.map₂ u₃)) :=
  Bicategory.twoFactorNaturalityIso
    (assocNat (G.map₂ (F.map₂ u₁)) (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (squareTensorLeft (G.map₂ (F.map₂ u₁))
        (G.chiNat (F.map₂ u₂) (F.map₂ u₃)))
      (G.chiNat (F.map₂ u₁) (F.map₂ u₂ ⊗ₜ F.map₂ u₃)))

/-- Source factorization: composite source pasting factored as prefix plus
mapped `F.omegaSrc`, carrying the full `(u₁, u₂, u₃)` boundary. -/
private def omegaSrcFactor (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        (omegaPrefixSrc F G f' g' h' ≫ G.map₂ (F.omegaSrc f' g' h')) ≅
      (omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h)) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (G.mapSquare (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃))

/-- Target factorization: middle pasting factored as converted prefix plus the
two mapped `F`-comparison factors. -/
private def omegaTgtFactor (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        (omegaPrefixTgt F G f' g' h' ≫
          (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
            G.map₂ (F.chiApp f' (g' ≫ h')))) ≅
      (omegaPrefixTgt F G f g h ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h)))) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (omegaPrefixTgtNat F G u₁ u₂ u₃)
    (Bicategory.twoFactorNaturalityIso
      (G.mapSquare (squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃)))
      (G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃))))

private theorem map_omegaSrcNatIso_raw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let n := TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃
    let split :=
      (G.homPf (F.obj a) (F.obj d)).mapComp
          (F.chiApp f g ▷ₜ F.map₁ h)
          (F.chiApp (f ≫ g) h ≫ F.map₂ (α_ₜ f g h)) ≪≫
        whiskerLeftIso
          ((G.homPf (F.obj a) (F.obj d)).map (F.chiApp f g ▷ₜ F.map₁ h))
          ((G.homPf (F.obj a) (F.obj d)).mapComp
            (F.chiApp (f ≫ g) h) (F.map₂ (α_ₜ f g h)))
    let split' :=
      (G.homPf (F.obj a) (F.obj d)).mapComp
          (F.chiApp f' g' ▷ₜ F.map₁ h')
          (F.chiApp (f' ≫ g') h' ≫ F.map₂ (α_ₜ f' g' h')) ≪≫
        whiskerLeftIso
          ((G.homPf (F.obj a) (F.obj d)).map (F.chiApp f' g' ▷ₜ F.map₁ h'))
          ((G.homPf (F.obj a) (F.obj d)).mapComp
            (F.chiApp (f' ≫ g') h') (F.map₂ (α_ₜ f' g' h')))
    ((G.homPf (F.obj a) (F.obj d)).mapSquare n).hom ≫
        (split.hom ▷ G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ◁ split'.hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (G.mapSquare (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃)))
          (Bicategory.twoFactorNaturalityIso
            (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
            (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))))).hom :=
  Pseudofunctor.map_threeFactorNaturalityIso
    (G.homPf (F.obj a) (F.obj d))
    (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃))
    (F.chiNat (u₁ ⊗ₜ u₂) u₃)
    (F.mapSquare (assocNat u₁ u₂ u₃))

private def omegaSrcSplit (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.map₂ ((F.chiApp f g ▷ₜ F.map₁ h) ≫
        (F.chiApp (f ≫ g) h ≫ F.map₂ (α_ₜ f g h))) ≅
      G.map₂ (F.chiApp f g ▷ₜ F.map₁ h) ≫
        (G.map₂ (F.chiApp (f ≫ g) h) ≫ G.map₂ (F.map₂ (α_ₜ f g h))) :=
  G.mapComp₃ (F.chiApp f g ▷ₜ F.map₁ h)
    (F.chiApp (f ≫ g) h) (F.map₂ (α_ₜ f g h))

private lemma omegaSrcSplit_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (Bicategory.twoFactorNaturalityIso
      (G.mapSquare (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃)))
      (Bicategory.twoFactorNaturalityIso
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
        (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))))).hom ≫
      ((omegaSrcSplit F G f g h).inv ▷
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
    (G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ◁
        (omegaSrcSplit F G f' g' h').inv) ≫
      (G.mapSquare (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃)).hom := by
  have hRaw := map_omegaSrcNatIso_raw F G u₁ u₂ u₃
  exact Bicategory.isoNaturalityInv _ _ (omegaSrcSplit F G f g h)
    (omegaSrcSplit F G f' g' h') hRaw

private def omegaMappedSrc (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.map₁ ((F.map₁ f ≫ F.map₁ g) ≫ F.map₁ h) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  G.map₂ (F.chiApp f g ▷ₜ F.map₁ h) ≫
    G.map₂ (F.chiApp (f ≫ g) h) ≫ G.map₂ (F.map₂ (α_ₜ f g h))

private def omegaMappedSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ≫
        omegaMappedSrc F G f' g' h' ≅
      omegaMappedSrc F G f g h ≫ G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (G.mapSquare (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
      (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))))

private def omegaMappedSrcFactor (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        (omegaPrefixSrc F G f' g' h' ≫ omegaMappedSrc F G f' g' h') ≅
      (omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (omegaMappedSrcNat F G u₁ u₂ u₃)

/-- The composite omega source with both composite `χ` components expanded
into their `G` and mapped-`F` factors. -/
private def omegaCompSrcExpanded (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  ((G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g)) ▷ₜ
      G.map₁ (F.map₁ h)) ≫
    ((G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      G.map₂ (F.chiApp (f ≫ g) h)) ≫
      G.map₂ (F.map₂ (α_ₜ f g h)))

/-- The composite-spelled omega source is the explicit `G`/`F` source. -/
private lemma compOmegaSrc_eq_expanded (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h =
      omegaCompSrcExpanded F G f g h := by
  simp only [TrihomData.omegaSrc, omegaCompSrcExpanded,
    TrihomData.comp_chiApp, TrihomData.comp_map₁, TrihomData.comp_map₂]
  rfl

/-- The three raw `G`/`F` naturality faces for
`omegaCompSrcExpanded`. -/
private def omegaCompSrcExpandedNat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaCompSrcExpanded F G f' g' h' ≅
      omegaCompSrcExpanded F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
        (G.mapSquare (F.chiNat u₁ u₂)))
      (G.map₂ (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)))
      (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))))

/-- The five-factor intermediate after distributing the first right whisker. -/
private def omegaExpandDistributed (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  (((G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
      (G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h))) ≫
    (G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      G.map₂ (F.chiApp (f ≫ g) h))) ≫
    G.map₂ (F.map₂ (α_ₜ f g h))

/-- Naturality of the five-factor distributed intermediate. -/
private def omegaExpandDistributedNat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaExpandDistributed F G f' g' h' ≅
      omegaExpandDistributed F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso
        (squareTensorRight
          (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
        (squareTensorRight
          (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))))
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))))
    (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃)))

/-- The right-associated intermediate immediately after distributing the
first right whisker and before the inverse associator. -/
private def omegaExpandDistributedRight (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  ((G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
    (G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h))) ≫
    ((G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      G.map₂ (F.chiApp (f ≫ g) h)) ≫
      G.map₂ (F.map₂ (α_ₜ f g h)))

/-- Naturality of the right-associated distributed intermediate. -/
private def omegaExpandDistributedRightNat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaExpandDistributedRight F G f' g' h' ≅
      omegaExpandDistributedRight F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso
      (squareTensorRight
        (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
      (squareTensorRight
        (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))))
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)))
      (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))))

/-- First intermediate in the explicit pre-slide associator path. -/
private def omegaExpandSlideBracket1 (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  ((G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
    (G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h))) ≫
    (((G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      G.map₂ (F.chiApp (f ≫ g) h)) ≫
      G.map₂ (F.map₂ (α_ₜ f g h))))

/-- Naturality of the first pre-slide bracket intermediate. -/
private def omegaExpandSlideBracket1Nat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaExpandSlideBracket1 F G f' g' h' ≅
      omegaExpandSlideBracket1 F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso
      (squareTensorRight
        (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
      (squareTensorRight
        (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))))
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)))
      (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))))

/-- Second intermediate in the explicit pre-slide associator path. -/
private def omegaExpandSlideBracket2 (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  ((G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
    (G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h))) ≫
    (G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      (G.map₂ (F.chiApp (f ≫ g) h) ≫
        G.map₂ (F.map₂ (α_ₜ f g h))))

/-- Naturality of the second pre-slide bracket intermediate. -/
private def omegaExpandSlideBracket2Nat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaExpandSlideBracket2 F G f' g' h' ≅
      omegaExpandSlideBracket2 F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso
      (squareTensorRight
        (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
      (squareTensorRight
        (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))))
    (Bicategory.twoFactorNaturalityIso
      (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
      (Bicategory.twoFactorNaturalityIso
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
        (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃)))))

/-- Third intermediate in the explicit pre-slide associator path. -/
private def omegaExpandSlideBracket3 (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  (G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
    ((G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)) ≫
      (G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
        (G.map₂ (F.chiApp (f ≫ g) h) ≫
          G.map₂ (F.map₂ (α_ₜ f g h)))))

/-- Naturality of the third pre-slide bracket intermediate. -/
private def omegaExpandSlideBracket3Nat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaExpandSlideBracket3 F G f' g' h' ≅
      omegaExpandSlideBracket3 F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (squareTensorRight
        (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃)))
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
        (Bicategory.twoFactorNaturalityIso
          (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
          (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))))))

/-- Rebracketing immediately before the `G.chiNatWhiskerRight` slide. -/
private def omegaExpandSlideSource (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  (G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
    (((G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)) ≫
      G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)) ≫
      (G.map₂ (F.chiApp (f ≫ g) h) ≫
        G.map₂ (F.map₂ (α_ₜ f g h))))

/-- Naturality before the `G.chiNatWhiskerRight` slide. -/
private def omegaExpandSlideSourceNat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaExpandSlideSource F G f' g' h' ≅
      omegaExpandSlideSource F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso
        (squareTensorRight
          (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃)))
        (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃)))
      (Bicategory.twoFactorNaturalityIso
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
        (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃)))))

/-- Rebracketing immediately after the `G.chiNatWhiskerRight` slide. -/
private def omegaExpandSlideTarget (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  (G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
    (((G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ≫
      G.map₂ (F.chiApp f g ▷ₜ F.map₁ h)) ≫
      (G.map₂ (F.chiApp (f ≫ g) h) ≫
        G.map₂ (F.map₂ (α_ₜ f g h)))))

/-- Naturality after the `G.chiNatWhiskerRight` slide. -/
private def omegaExpandSlideTargetNat (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaExpandSlideTarget F G f' g' h' ≅
      omegaExpandSlideTarget F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ u₁ ⊗ₜ F.map₂ u₂) (F.map₂ u₃))
        (G.mapSquare
          (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃))))
      (Bicategory.twoFactorNaturalityIso
        (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
        (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃)))))

/-- The raw three-face naturality transported to the composite-spelled omega
source at both endpoints. -/
private def omegaCompSrcExpandedNatTransported (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
        K.omegaSrc f' g' h' ≅
      K.omegaSrc f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := omegaCompSrcExpandedNat F G u₁ u₂ u₃
  let Y := ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
      G.map₂ (F.map₂ u₃)) ≫ omegaCompSrcExpanded F G f' g' h'
  let Y' := ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
    K.omegaSrc f' g' h'
  let Z := omegaCompSrcExpanded F G f g h ≫
    G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
  let Z' := K.omegaSrc f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))
  have hY : Y = Y' := by
    dsimp only [Y, Y', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaSrc_eq_expanded F G f' g' h']
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaSrc_eq_expanded F G f g h]
    rfl
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  exact cast hType n

private lemma omegaCompSrcExpandedNatTransported_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    HEq (omegaCompSrcExpandedNatTransported F G u₁ u₂ u₃)
      (omegaCompSrcExpandedNat F G u₁ u₂ u₃) := by
  unfold omegaCompSrcExpandedNatTransported
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := omegaCompSrcExpandedNat F G u₁ u₂ u₃
  let Y := ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
      G.map₂ (F.map₂ u₃)) ≫ omegaCompSrcExpanded F G f' g' h'
  let Y' := ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
    K.omegaSrc f' g' h'
  let Z := omegaCompSrcExpanded F G f g h ≫
    G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
  let Z' := K.omegaSrc f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))
  have hY : Y = Y' := by
    dsimp only [Y, Y', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaSrc_eq_expanded F G f' g' h']
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaSrc_eq_expanded F G f g h]
    rfl
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  change HEq (cast hType n) n
  exact cast_heq _ _

private lemma omegaCompSrcExpandedNatTransported_hom_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    HEq (omegaCompSrcExpandedNatTransported F G u₁ u₂ u₃).hom
      (omegaCompSrcExpandedNat F G u₁ u₂ u₃).hom := by
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  have hY :
      ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫ K.omegaSrc f' g' h' =
        ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ≫ omegaCompSrcExpanded F G f' g' h' := by
    dsimp only [K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaSrc_eq_expanded F G f' g' h']
    rfl
  have hZ :
      K.omegaSrc f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) =
        omegaCompSrcExpanded F G f g h ≫
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by
    dsimp only [K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaSrc_eq_expanded F G f g h]
    rfl
  exact CategoryTheory.heq_iso_hom hY hZ
    (omegaCompSrcExpandedNatTransported_heq F G u₁ u₂ u₃)

private lemma compOmegaSrcNatIso_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    HEq (TrihomData.omegaSrcNatIso K u₁ u₂ u₃)
      (omegaCompSrcExpandedNatTransported F G u₁ u₂ u₃) := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let isoK := TrihomData.omegaSrcNatIso K u₁ u₂ u₃
  let rawChi₁ := Bicategory.twoFactorNaturalityIso
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
    (G.mapSquare (F.chiNat u₁ u₂))
  let rawChi₂ := Bicategory.twoFactorNaturalityIso
    (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
    (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
  let rawSq := G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))
  have hChi₁ :
      HEq (K.chiNat u₁ u₂) rawChi₁ :=
    (heq_of_eq (TrihomData.comp_chiNat
      F.toTrihomData G.toTrihomData u₁ u₂)).trans
      (compChiNatPasting_heq F.toTrihomData G.toTrihomData u₁ u₂)
  have hChi₂ :
      HEq (K.chiNat (u₁ ⊗ₜ u₂) u₃) rawChi₂ :=
    (heq_of_eq (TrihomData.comp_chiNat
      F.toTrihomData G.toTrihomData (u₁ ⊗ₜ u₂) u₃)).trans
      (compChiNatPasting_heq F.toTrihomData G.toTrihomData (u₁ ⊗ₜ u₂) u₃)
  have hSq :
      HEq (K.mapSquare (assocNat u₁ u₂ u₃)) rawSq :=
    heq_of_eq (TrihomData.comp_mapSquare F.toTrihomData G.toTrihomData
      (assocNat u₁ u₂ u₃))
  let leadK := squareTensorRight (K.chiNat u₁ u₂) (K.map₂ u₃)
  let leadRaw := squareTensorRight rawChi₁ (G.map₂ (F.map₂ u₃))
  have hq :
      K.chiApp f' g' =
        G.chiApp (F.map₁ f') (F.map₁ g') ≫ G.map₂ (F.chiApp f' g') := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData f' g'
  have hp :
      K.chiApp f g =
        G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g) := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData f g
  have hLead : HEq leadK leadRaw := by
    dsimp only [leadK, leadRaw, K, TrihomData.comp_map₁, TrihomData.comp_map₂]
    exact TricategoryStruct.squareTensorRight_heq'
      (q := K.chiApp f' g')
      (Q := G.chiApp (F.map₁ f') (F.map₁ g') ≫ G.map₂ (F.chiApp f' g'))
      (p' := K.chiApp f g)
      (P' := G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g))
      (s := K.chiNat u₁ u₂) (S := rawChi₁)
      hq hp hChi₁ (G.map₂ (F.map₂ u₃))
  let tailK := Bicategory.twoFactorNaturalityIso
    (K.chiNat (u₁ ⊗ₜ u₂) u₃) (K.mapSquare (assocNat u₁ u₂ u₃))
  let tailRaw := Bicategory.twoFactorNaturalityIso rawChi₂ rawSq
  have hTailX :
      K.map₂ (u₁ ⊗ₜ u₂) ⊗ₜ K.map₂ u₃ =
        G.map₂ (F.map₂ (u₁ ⊗ₜ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃) := by
    rfl
  have hTailA' :
      K.chiApp (f' ≫ g') h' =
        G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h') ≫
          G.map₂ (F.chiApp (f' ≫ g') h') := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData (f' ≫ g') h'
  have hTailA :
      K.chiApp (f ≫ g) h =
        G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
          G.map₂ (F.chiApp (f ≫ g) h) := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData (f ≫ g) h
  have hTailY :
      K.map₂ ((u₁ ⊗ₜ u₂) ⊗ₜ u₃) =
        G.map₂ (F.map₂ ((u₁ ⊗ₜ u₂) ⊗ₜ u₃)) := by
    rfl
  have hTailB' :
      K.map₂ (α_ₜ f' g' h') = G.map₂ (F.map₂ (α_ₜ f' g' h')) := by
    rfl
  have hTailB :
      K.map₂ (α_ₜ f g h) = G.map₂ (F.map₂ (α_ₜ f g h)) := by
    rfl
  have hTailZ :
      K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) =
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by
    rfl
  have hTail : HEq tailK tailRaw := by
    exact Bicategory.twoFactorNaturalityIso_heq hTailX hTailA' hTailA hTailY
      hTailB' hTailB hTailZ hChi₂ hSq
  have hOuterX :
      (K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃ =
        (G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃) := by
    rfl
  have hOuterA' :
      K.chiApp f' g' ▷ₜ K.map₁ h' =
        (G.chiApp (F.map₁ f') (F.map₁ g') ≫
          G.map₂ (F.chiApp f' g')) ▷ₜ G.map₁ (F.map₁ h') := by
    dsimp only [K, TrihomData.comp_map₁]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f' g']
    rfl
  have hOuterA :
      K.chiApp f g ▷ₜ K.map₁ h =
        (G.chiApp (F.map₁ f) (F.map₁ g) ≫
          G.map₂ (F.chiApp f g)) ▷ₜ G.map₁ (F.map₁ h) := by
    dsimp only [K, TrihomData.comp_map₁]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f g]
    rfl
  have hOuterY :
      K.map₂ (u₁ ⊗ₜ u₂) ⊗ₜ K.map₂ u₃ =
        G.map₂ (F.map₂ (u₁ ⊗ₜ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃) := by
    rfl
  have hOuterB' :
      K.chiApp (f' ≫ g') h' ≫ K.map₂ (α_ₜ f' g' h') =
        (G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h') ≫
          G.map₂ (F.chiApp (f' ≫ g') h')) ≫
          G.map₂ (F.map₂ (α_ₜ f' g' h')) := by
    dsimp only [K, TrihomData.comp_map₂]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (f' ≫ g') h']
    rfl
  have hOuterB :
      K.chiApp (f ≫ g) h ≫ K.map₂ (α_ₜ f g h) =
        (G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
          G.map₂ (F.chiApp (f ≫ g) h)) ≫
          G.map₂ (F.map₂ (α_ₜ f g h)) := by
    dsimp only [K, TrihomData.comp_map₂]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (f ≫ g) h]
    rfl
  have hOuterZ :
      K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) =
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by
    rfl
  have hOuter :
      HEq (Bicategory.twoFactorNaturalityIso leadK tailK)
        (Bicategory.twoFactorNaturalityIso leadRaw tailRaw) := by
    exact Bicategory.twoFactorNaturalityIso_heq hOuterX hOuterA' hOuterA hOuterY
      hOuterB' hOuterB hOuterZ hLead hTail
  have hIsoRaw :
      HEq isoK (omegaCompSrcExpandedNat F G u₁ u₂ u₃) := by
    change HEq
      (Bicategory.twoFactorNaturalityIso leadK tailK)
      (Bicategory.twoFactorNaturalityIso leadRaw tailRaw)
    exact hOuter
  exact hIsoRaw.trans
    (omegaCompSrcExpandedNatTransported_heq F G u₁ u₂ u₃).symm

private lemma compOmegaSrcNat_eq_transported
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.omegaSrcNat u₁ u₂ u₃ =
      (omegaCompSrcExpandedNatTransported F G u₁ u₂ u₃).hom := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let isoK := TrihomData.omegaSrcNatIso K u₁ u₂ u₃
  have hData : isoK.hom = K.omegaSrcNat u₁ u₂ u₃ := by
    simpa only [isoK] using TrihomData.omegaSrcNatIso_hom K u₁ u₂ u₃
  have hIso := compOmegaSrcNatIso_heq F G u₁ u₂ u₃
  have hIsoHom :
      HEq isoK.hom (omegaCompSrcExpandedNatTransported F G u₁ u₂ u₃).hom :=
    CategoryTheory.heq_iso_hom rfl rfl hIso
  exact eq_of_heq ((heq_of_eq hData.symm).trans hIsoHom)

private def omegaSrcCollapse (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) :=
  Bicategory.twoFactorComparisonIso
    (Iso.refl (omegaPrefixSrc F G f g h)) (omegaSrcSplit F G f g h).symm

private lemma omegaSrcCollapse_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaMappedSrcFactor F G u₁ u₂ u₃).hom ≫
        ((omegaSrcCollapse F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁ (omegaSrcCollapse F G f' g' h').hom) ≫
        (omegaSrcFactor F G u₁ u₂ u₃).hom := by
  have hPrefix :
      (omegaPrefixSrcNat F G u₁ u₂ u₃).hom ≫
          ((Iso.refl (omegaPrefixSrc F G f g h)).hom ▷
            G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃)) =
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
            G.map₂ (F.map₂ u₃)) ◁
            (Iso.refl (omegaPrefixSrc F G f' g' h')).hom) ≫
          (omegaPrefixSrcNat F G u₁ u₂ u₃).hom := by
    simp
  exact Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl (omegaPrefixSrc F G f g h))
    (Iso.refl (omegaPrefixSrc F G f' g' h'))
    (omegaSrcSplit F G f g h).symm (omegaSrcSplit F G f' g' h').symm
    (omegaPrefixSrcNat F G u₁ u₂ u₃) (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (omegaMappedSrcNat F G u₁ u₂ u₃)
    (G.mapSquare (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃))
    hPrefix (omegaSrcSplit_naturality F G u₁ u₂ u₃)

private def omegaExpandWhiskerStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaCompSrcExpanded F G f g h ≅
      omegaExpandDistributedRight F G f g h :=
  Bicategory.twoFactorComparisonIso
      (whiskerRightComp (G.chiApp (F.map₁ f) (F.map₁ g))
        (G.map₂ (F.chiApp f g)) (G.map₁ (F.map₁ h)))
      (Iso.refl _)

private def omegaExpandReassocStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandDistributedRight F G f g h ≅
      omegaExpandDistributed F G f g h :=
  (α_
    ((G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
      (G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)))
    (G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      G.map₂ (F.chiApp (f ≫ g) h))
    (G.map₂ (F.map₂ (α_ₜ f g h)))).symm

private def omegaExpandDistributeStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaCompSrcExpanded F G f g h ≅
      omegaExpandDistributed F G f g h :=
  omegaExpandWhiskerStageRaw F G f g h ≪≫
    omegaExpandReassocStageRaw F G f g h

private def omegaExpandSlidePreStep1 (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandDistributed F G f g h ≅
      omegaExpandSlideBracket1 F G f g h := by
  let t := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let m := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂ := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let n := G.map₂ (F.chiApp (f ≫ g) h)
  let p := G.map₂ (F.map₂ (α_ₜ f g h))
  exact α_ (t ≫ m) (g₂ ≫ n) p

private def omegaExpandSlidePreStep2 (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandSlideBracket1 F G f g h ≅
      omegaExpandSlideBracket2 F G f g h := by
  let t := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let m := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂ := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let n := G.map₂ (F.chiApp (f ≫ g) h)
  let p := G.map₂ (F.map₂ (α_ₜ f g h))
  exact whiskerLeftIso (t ≫ m) (α_ g₂ n p)

private def omegaExpandSlidePreStep3 (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandSlideBracket2 F G f g h ≅
      omegaExpandSlideBracket3 F G f g h := by
  let t := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let m := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂ := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let n := G.map₂ (F.chiApp (f ≫ g) h)
  let p := G.map₂ (F.map₂ (α_ₜ f g h))
  exact α_ t m (g₂ ≫ (n ≫ p))

private def omegaExpandSlidePreStep4 (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandSlideBracket3 F G f g h ≅
      omegaExpandSlideSource F G f g h := by
  let t := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let m := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂ := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let n := G.map₂ (F.chiApp (f ≫ g) h)
  let p := G.map₂ (F.map₂ (α_ₜ f g h))
  exact whiskerLeftIso t (α_ m g₂ (n ≫ p)).symm

private def omegaExpandSlidePreStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandDistributed F G f g h ≅
      omegaExpandSlideSource F G f g h :=
  (((omegaExpandSlidePreStep1 F G f g h ≪≫
    omegaExpandSlidePreStep2 F G f g h) ≪≫
    omegaExpandSlidePreStep3 F G f g h) ≪≫
    omegaExpandSlidePreStep4 F G f g h)

private def omegaExpandChiSlideStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandSlideSource F G f g h ≅
      omegaExpandSlideTarget F G f g h :=
  whiskerLeftIso
    (G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h))
    (whiskerRightIso
      (G.chiNatWhiskerRight (F.chiApp f g) (F.map₁ h))
      (G.map₂ (F.chiApp (f ≫ g) h) ≫
        G.map₂ (F.map₂ (α_ₜ f g h))))

private def omegaExpandSlidePostStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandSlideTarget F G f g h ≅
      omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h := by
  let t :=
    G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let a := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let b := G.map₂ (F.chiApp f g ▷ₜ F.map₁ h)
  let tail :=
    G.map₂ (F.chiApp (f ≫ g) h) ≫ G.map₂ (F.map₂ (α_ₜ f g h))
  exact whiskerLeftIso t (α_ a b tail) ≪≫ (α_ t a (b ≫ tail)).symm

private def omegaExpandSlideStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandDistributed F G f g h ≅
      omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h :=
  (omegaExpandSlidePreStageRaw F G f g h ≪≫
    omegaExpandChiSlideStageRaw F G f g h) ≪≫
    omegaExpandSlidePostStageRaw F G f g h

private def omegaExpandMappedStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaCompSrcExpanded F G f g h ≅
      omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h :=
  omegaExpandDistributeStageRaw F G f g h ≪≫
    omegaExpandSlideStageRaw F G f g h

/-- The raw mapped stage transported to the composite-spelled omega source. -/
private def omegaExpandMappedStage (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h ≅
      omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h := by
  rw [compOmegaSrc_eq_expanded F G f g h]
  exact omegaExpandMappedStageRaw F G f g h

private lemma omegaExpandMappedStage_heq (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (omegaExpandMappedStage F G f g h)
      (omegaExpandMappedStageRaw F G f g h) := by
  unfold omegaExpandMappedStage
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := omegaExpandMappedStageRaw F G f g h
  let Y := omegaCompSrcExpanded F G f g h
  let Y' := K.omegaSrc f g h
  let Z := omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h
  have hY : Y = Y' := (compOmegaSrc_eq_expanded F G f g h).symm
  have hType : (Y ≅ Z) = (Y' ≅ Z) := by
    rw [hY]
    rfl
  change HEq (cast hType n) n
  exact cast_heq _ _

private lemma omegaExpandMappedStage_hom_heq (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (omegaExpandMappedStage F G f g h).hom
      (omegaExpandMappedStageRaw F G f g h).hom := by
  exact CategoryTheory.heq_iso_hom
    (compOmegaSrc_eq_expanded F G f g h) rfl
    (omegaExpandMappedStage_heq F G f g h)

private lemma omegaExpandLeadingWhisker_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (squareTensorRight
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
        (G.mapSquare (F.chiNat u₁ u₂)))
      (G.map₂ (F.map₂ u₃))).hom ≫
        ((whiskerRightComp
          (G.chiApp (F.map₁ f) (F.map₁ g))
          (G.map₂ (F.chiApp f g))
          (G.map₁ (F.map₁ h))).hom ▷
            (G.map₂ (F.map₂ (u₁ ⊗ₜ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (whiskerRightComp
            (G.chiApp (F.map₁ f') (F.map₁ g'))
            (G.map₂ (F.chiApp f' g'))
            (G.map₁ (F.map₁ h'))).hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (squareTensorRight
            (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
            (G.map₂ (F.map₂ u₃)))
          (squareTensorRight
            (G.mapSquare (F.chiNat u₁ u₂))
            (G.map₂ (F.map₂ u₃)))).hom := by
  exact TricategoryStruct.whiskerRightComp_twoFactorNaturality
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
    (G.mapSquare (F.chiNat u₁ u₂))
    (G.map₂ (F.map₂ u₃))

private lemma omegaExpandWhiskerStageRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaCompSrcExpandedNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandWhiskerStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandWhiskerStageRaw F G f' g' h').hom) ≫
        (omegaExpandDistributedRightNat F G u₁ u₂ u₃).hom := by
  let nA := squareTensorRight
    (Bicategory.twoFactorNaturalityIso
      (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
      (G.mapSquare (F.chiNat u₁ u₂)))
    (G.map₂ (F.map₂ u₃))
  let mA := Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
      (G.map₂ (F.map₂ u₃)))
    (squareTensorRight
      (G.mapSquare (F.chiNat u₁ u₂))
      (G.map₂ (F.map₂ u₃)))
  let nB := Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso
      (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
      (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)))
    (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃)))
  let i₀ := whiskerRightComp
    (G.chiApp (F.map₁ f) (F.map₁ g))
    (G.map₂ (F.chiApp f g)) (G.map₁ (F.map₁ h))
  let i₁ := whiskerRightComp
    (G.chiApp (F.map₁ f') (F.map₁ g'))
    (G.map₂ (F.chiApp f' g')) (G.map₁ (F.map₁ h'))
  let T₀ :=
    (G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      G.map₂ (F.chiApp (f ≫ g) h)) ≫
      G.map₂ (F.map₂ (α_ₜ f g h))
  let T₁ :=
    (G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h') ≫
      G.map₂ (F.chiApp (f' ≫ g') h')) ≫
      G.map₂ (F.map₂ (α_ₜ f' g' h'))
  have hA := omegaExpandLeadingWhisker_naturality F G u₁ u₂ u₃
  have hB :
      nB.hom ≫ ((Iso.refl T₀).hom ▷
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      ((G.map₂ (F.map₂ (u₁ ⊗ₜ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ◁
        (Iso.refl T₁).hom) ≫ nB.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nB.hom
  have hCong := Bicategory.twoFactorNaturalityIso_congr
    i₀ i₁ (Iso.refl T₀) (Iso.refl T₁)
    nA mA nB nB hA hB
  simpa only [omegaCompSrcExpandedNat, omegaCompSrcExpanded,
    omegaExpandDistributedRightNat, omegaExpandDistributedRight,
    omegaExpandWhiskerStageRaw, nA, mA, nB, i₀, i₁, T₀, T₁] using hCong

private lemma omegaExpandReassocStageRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandDistributedRightNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandReassocStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandReassocStageRaw F G f' g' h').hom) ≫
        (omegaExpandDistributedNat F G u₁ u₂ u₃).hom := by
  let nA := Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (G.chiNat (F.map₂ u₁) (F.map₂ u₂))
      (G.map₂ (F.map₂ u₃)))
    (squareTensorRight
      (G.mapSquare (F.chiNat u₁ u₂))
      (G.map₂ (F.map₂ u₃)))
  let nB := Bicategory.twoFactorNaturalityIso
    (G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃))
    (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
  let nC := G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))
  let a₀ := α_
    ((G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
      (G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)))
    (G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
      G.map₂ (F.chiApp (f ≫ g) h))
    (G.map₂ (F.map₂ (α_ₜ f g h)))
  let a₁ := α_
    ((G.chiApp (F.map₁ f') (F.map₁ g') ▷ₜ G.map₁ (F.map₁ h')) ≫
      (G.map₂ (F.chiApp f' g') ▷ₜ G.map₁ (F.map₁ h')))
    (G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h') ≫
      G.map₂ (F.chiApp (f' ≫ g') h'))
    (G.map₂ (F.map₂ (α_ₜ f' g' h')))
  have hForward := Bicategory.threeFactorReassocNaturality nA nB nC
  have hInverse := Bicategory.isoNaturalityInv
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso nA nB) nC).hom
    (Bicategory.twoFactorNaturalityIso nA
      (Bicategory.twoFactorNaturalityIso nB nC)).hom
    a₀ a₁ hForward
  simpa only [omegaExpandDistributedRightNat, omegaExpandDistributedRight,
    omegaExpandDistributedNat, omegaExpandDistributed,
    omegaExpandReassocStageRaw, nA, nB, nC, a₀, a₁,
    Iso.symm_hom] using hInverse

private lemma omegaExpandDistributeStageRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaCompSrcExpandedNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandDistributeStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandDistributeStageRaw F G f' g' h').hom) ≫
        (omegaExpandDistributedNat F G u₁ u₂ u₃).hom := by
  dsimp only [omegaExpandDistributeStageRaw]
  exact Bicategory.twoStepNaturality
    (nA := (omegaCompSrcExpandedNat F G u₁ u₂ u₃).hom)
    (nB := (omegaExpandDistributedRightNat F G u₁ u₂ u₃).hom)
    (nC := (omegaExpandDistributedNat F G u₁ u₂ u₃).hom)
    (i₀ := (omegaExpandWhiskerStageRaw F G f g h).hom)
    (i₁ := (omegaExpandWhiskerStageRaw F G f' g' h').hom)
    (j₀ := (omegaExpandReassocStageRaw F G f g h).hom)
    (j₁ := (omegaExpandReassocStageRaw F G f' g' h').hom)
    (omegaExpandWhiskerStageRaw_naturality F G u₁ u₂ u₃)
    (omegaExpandReassocStageRaw_naturality F G u₁ u₂ u₃)

private lemma omegaExpandSlidePreStep1_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandDistributedNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandSlidePreStep1 F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandSlidePreStep1 F G f' g' h').hom) ≫
        (omegaExpandSlideBracket1Nat F G u₁ u₂ u₃).hom := by
  let nt := squareTensorRight
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nm := squareTensorRight
    (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))
  let ng := G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃)
  let nn := G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)
  let np := G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))
  have hAssoc := Bicategory.threeFactorReassocNaturality
    (Bicategory.twoFactorNaturalityIso nt nm)
    (Bicategory.twoFactorNaturalityIso ng nn) np
  simpa only [omegaExpandDistributedNat, omegaExpandDistributed,
    omegaExpandSlideBracket1Nat, omegaExpandSlideBracket1,
    omegaExpandSlidePreStep1, nt, nm, ng, nn, np] using hAssoc

private lemma omegaExpandSlidePreStep2_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandSlideBracket1Nat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandSlidePreStep2 F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandSlidePreStep2 F G f' g' h').hom) ≫
        (omegaExpandSlideBracket2Nat F G u₁ u₂ u₃).hom := by
  let nt := squareTensorRight
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nm := squareTensorRight
    (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))
  let ng := G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃)
  let nn := G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)
  let np := G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))
  let nA := Bicategory.twoFactorNaturalityIso nt nm
  let nB := Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso ng nn) np
  let mB := Bicategory.twoFactorNaturalityIso ng
    (Bicategory.twoFactorNaturalityIso nn np)
  have hB := Bicategory.threeFactorReassocNaturality ng nn np
  have hCong := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl _) (Iso.refl _) (α_ _ _ _) (α_ _ _ _)
    nA nA nB mB (by simp) hB
  simpa only [omegaExpandSlideBracket1Nat, omegaExpandSlideBracket1,
    omegaExpandSlideBracket2Nat, omegaExpandSlideBracket2,
    omegaExpandSlidePreStep2, nt, nm, ng, nn, np, nA, nB, mB,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp] using hCong

private lemma omegaExpandSlidePreStep3_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandSlideBracket2Nat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandSlidePreStep3 F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandSlidePreStep3 F G f' g' h').hom) ≫
        (omegaExpandSlideBracket3Nat F G u₁ u₂ u₃).hom := by
  let nt := squareTensorRight
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nm := squareTensorRight
    (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))
  let ng := G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃)
  let nn := G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)
  let np := G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))
  let tailNat := Bicategory.twoFactorNaturalityIso ng
    (Bicategory.twoFactorNaturalityIso nn np)
  have hAssoc := Bicategory.threeFactorReassocNaturality nt nm tailNat
  simpa only [omegaExpandSlideBracket2Nat, omegaExpandSlideBracket2,
    omegaExpandSlideBracket3Nat, omegaExpandSlideBracket3,
    omegaExpandSlidePreStep3, nt, nm, ng, nn, np, tailNat] using hAssoc

private lemma omegaExpandSlidePreStep4_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandSlideBracket3Nat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandSlidePreStep4 F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandSlidePreStep4 F G f' g' h').hom) ≫
        (omegaExpandSlideSourceNat F G u₁ u₂ u₃).hom := by
  let nt := squareTensorRight
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nm := squareTensorRight
    (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))
  let ng := G.chiNat (F.map₂ (u₁ ⊗ₜ u₂)) (F.map₂ u₃)
  let nn := G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃)
  let np := G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃))
  let tailNat := Bicategory.twoFactorNaturalityIso nn np
  let nB := Bicategory.twoFactorNaturalityIso nm
    (Bicategory.twoFactorNaturalityIso ng tailNat)
  let mB := Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso nm ng) tailNat
  let t₀ := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let t₁ := G.chiApp (F.map₁ f') (F.map₁ g') ▷ₜ G.map₁ (F.map₁ h')
  let m₀ := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let m₁ := G.map₂ (F.chiApp f' g') ▷ₜ G.map₁ (F.map₁ h')
  let g₀ := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let g₁ := G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h')
  let n₀ := G.map₂ (F.chiApp (f ≫ g) h)
  let n₁ := G.map₂ (F.chiApp (f' ≫ g') h')
  let p₀ := G.map₂ (F.map₂ (α_ₜ f g h))
  let p₁ := G.map₂ (F.map₂ (α_ₜ f' g' h'))
  let a₀ := α_ m₀ g₀ (n₀ ≫ p₀)
  let a₁ := α_ m₁ g₁ (n₁ ≫ p₁)
  have hForward := Bicategory.threeFactorReassocNaturality nm ng tailNat
  have hInverse := Bicategory.isoNaturalityInv mB.hom nB.hom a₀ a₁ hForward
  have hCong := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl t₀) (Iso.refl t₁) a₀.symm a₁.symm
    nt nt nB mB (by simp) hInverse
  simpa only [omegaExpandSlideBracket3Nat, omegaExpandSlideBracket3,
    omegaExpandSlideSourceNat, omegaExpandSlideSource,
    omegaExpandSlidePreStep4, nt, nm, ng, nn, np, tailNat, nB, mB,
    t₀, t₁, m₀, m₁, g₀, g₁, n₀, n₁, p₀, p₁, a₀, a₁,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp] using hCong

private lemma omegaExpandSlidePreStageRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandDistributedNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandSlidePreStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandSlidePreStageRaw F G f' g' h').hom) ≫
        (omegaExpandSlideSourceNat F G u₁ u₂ u₃).hom := by
  dsimp only [omegaExpandSlidePreStageRaw]
  exact Bicategory.fourStepNaturality
    (nA := (omegaExpandDistributedNat F G u₁ u₂ u₃).hom)
    (nB := (omegaExpandSlideBracket1Nat F G u₁ u₂ u₃).hom)
    (nC := (omegaExpandSlideBracket2Nat F G u₁ u₂ u₃).hom)
    (nD := (omegaExpandSlideBracket3Nat F G u₁ u₂ u₃).hom)
    (nE := (omegaExpandSlideSourceNat F G u₁ u₂ u₃).hom)
    (i₀ := (omegaExpandSlidePreStep1 F G f g h).hom)
    (i₁ := (omegaExpandSlidePreStep1 F G f' g' h').hom)
    (j₀ := (omegaExpandSlidePreStep2 F G f g h).hom)
    (j₁ := (omegaExpandSlidePreStep2 F G f' g' h').hom)
    (k₀ := (omegaExpandSlidePreStep3 F G f g h).hom)
    (k₁ := (omegaExpandSlidePreStep3 F G f' g' h').hom)
    (l₀ := (omegaExpandSlidePreStep4 F G f g h).hom)
    (l₁ := (omegaExpandSlidePreStep4 F G f' g' h').hom)
    (omegaExpandSlidePreStep1_naturality F G u₁ u₂ u₃)
    (omegaExpandSlidePreStep2_naturality F G u₁ u₂ u₃)
    (omegaExpandSlidePreStep3_naturality F G u₁ u₂ u₃)
    (omegaExpandSlidePreStep4_naturality F G u₁ u₂ u₃)

private lemma omegaExpandChiSlide_naturality_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let q₀ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ≫ F.chiApp f' g',
        F.map₂ u₃ ≫ 𝟙 (F.map₁ h'))
    let q₁ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      (F.chiApp f g ≫ F.map₂ (u₁ ⊗ₜ u₂),
        𝟙 (F.map₁ h) ≫ F.map₂ u₃)
    let β : q₀ ⟶ q₁ :=
      ((F.chiNat u₁ u₂).hom,
        ((ρ_ (F.map₂ u₃)) ≪≫ (λ_ (F.map₂ u₃)).symm).hom)
    ((chiSrc G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)).map₂ β ▷
        G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h')) ≫
        (G.chiNat q₁.1 q₁.2).hom =
      (G.chiNat q₀.1 q₀.2).hom ≫
        (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
          (chiTgt G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)).map₂ β) := by
  dsimp only
  let q₀ :
      (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
        (F.map₁ (f' ≫ g'), F.map₁ h') :=
    ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ≫ F.chiApp f' g',
      F.map₂ u₃ ≫ 𝟙 (F.map₁ h'))
  let q₁ :
      (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
        (F.map₁ (f' ≫ g'), F.map₁ h') :=
    (F.chiApp f g ≫ F.map₂ (u₁ ⊗ₜ u₂),
      𝟙 (F.map₁ h) ≫ F.map₂ u₃)
  let β : q₀ ⟶ q₁ :=
    ((F.chiNat u₁ u₂).hom,
      (show
        (F.map₂ u₃ ≫ 𝟙 (F.map₁ h')) ⟶
          (𝟙 (F.map₁ h) ≫ F.map₂ u₃) from
        ((ρ_ (F.map₂ u₃)) ≪≫ (λ_ (F.map₂ u₃)).symm).hom))
  exact (G.chi (F.obj a) (F.obj c) (F.obj d)).hom.naturality_naturality
    (a := (F.map₁ f ≫ F.map₁ g, F.map₁ h))
    (b := (F.map₁ (f' ≫ g'), F.map₁ h'))
    (f := q₀) (g := q₁) β

private lemma omegaExpandChiSlide_chiSrc_map₂_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let q₀ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ≫ F.chiApp f' g',
        F.map₂ u₃ ≫ 𝟙 (F.map₁ h'))
    let q₁ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      (F.chiApp f g ≫ F.map₂ (u₁ ⊗ₜ u₂),
        𝟙 (F.map₁ h) ≫ F.map₂ u₃)
    let β : q₀ ⟶ q₁ :=
      ((F.chiNat u₁ u₂).hom,
        (show
          (F.map₂ u₃ ≫ 𝟙 (F.map₁ h')) ⟶
            (𝟙 (F.map₁ h) ≫ F.map₂ u₃) from
          ((ρ_ (F.map₂ u₃)) ≪≫ (λ_ (F.map₂ u₃)).symm).hom))
    (chiSrc G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)).map₂ β =
      (TricategoryStruct.comp'
        (a := G.obj (F.obj a)) (b := G.obj (F.obj c))
        (c := G.obj (F.obj d))).map₂
        ((G.homPf (F.obj a) (F.obj c)).map₂ (F.chiNat u₁ u₂).hom,
          (G.homPf (F.obj c) (F.obj d)).map₂
            (((ρ_ (F.map₂ u₃)) ≪≫ (λ_ (F.map₂ u₃)).symm).hom)) := by
  dsimp only
  rfl

set_option backward.isDefEq.respectTransparency false in
private def omegaExpandChiSlideSourceLeftCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
    let q := F.chiApp f' g'
    let w := F.map₂ u₃
    (G.map₂ p ⊗ₜ G.map₂ w) ≫
        (G.map₂ q ▷ₜ G.map₁ (F.map₁ h')) ≅
      G.map₂ (p ≫ q) ⊗ₜ G.map₂ (w ≫ 𝟙 (F.map₁ h')) := by
  dsimp only
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let q := F.chiApp f' g'
  let w := F.map₂ u₃
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj c))
    (c := G.obj (F.obj d))
  let e₂ :=
    (G.homPf (F.obj c) (F.obj d)).mapComp w (𝟙 (F.map₁ h')) ≪≫
      whiskerLeftIso (G.map₂ w) (G.mapId₂ (F.map₁ h'))
  exact
    (mU.mapComp
      (a := (G.map₁ (F.map₁ f ≫ F.map₁ g), G.map₁ (F.map₁ h)))
      (b := (G.map₁ (F.map₁ f' ≫ F.map₁ g'), G.map₁ (F.map₁ h')))
      (c := (G.map₁ (F.map₁ (f' ≫ g')), G.map₁ (F.map₁ h')))
      (G.map₂ p, G.map₂ w)
      (G.map₂ q, 𝟙 (G.map₁ (F.map₁ h')))).symm ≪≫
      (mU.map₂Iso
        (((G.homPf (F.obj a) (F.obj c)).mapComp p q).prod e₂)).symm

set_option backward.isDefEq.respectTransparency false in
private def omegaExpandChiSlideSourceRightCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let p := F.chiApp f g
    let q := F.map₂ (u₁ ⊗ₜ u₂)
    let w := F.map₂ u₃
    (G.map₂ p ▷ₜ G.map₁ (F.map₁ h)) ≫
        (G.map₂ q ⊗ₜ G.map₂ w) ≅
      G.map₂ (p ≫ q) ⊗ₜ G.map₂ (𝟙 (F.map₁ h) ≫ w) := by
  dsimp only
  let p := F.chiApp f g
  let q := F.map₂ (u₁ ⊗ₜ u₂)
  let w := F.map₂ u₃
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj c))
    (c := G.obj (F.obj d))
  let e₂ :=
    (G.homPf (F.obj c) (F.obj d)).mapComp (𝟙 (F.map₁ h)) w ≪≫
      whiskerRightIso (G.mapId₂ (F.map₁ h)) (G.map₂ w)
  exact
    (mU.mapComp
      (a := (G.map₁ (F.map₁ f ≫ F.map₁ g), G.map₁ (F.map₁ h)))
      (b := (G.map₁ (F.map₁ (f ≫ g)), G.map₁ (F.map₁ h)))
      (c := (G.map₁ (F.map₁ (f' ≫ g')), G.map₁ (F.map₁ h')))
      (G.map₂ p, 𝟙 (G.map₁ (F.map₁ h)))
      (G.map₂ q, G.map₂ w)).symm ≪≫
      (mU.map₂Iso
        (((G.homPf (F.obj a) (F.obj c)).mapComp p q).prod e₂)).symm

set_option backward.isDefEq.respectTransparency false in
private lemma omegaExpandChiSlide_source_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let q₀ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ≫ F.chiApp f' g',
        F.map₂ u₃ ≫ 𝟙 (F.map₁ h'))
    let q₁ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      (F.chiApp f g ≫ F.map₂ (u₁ ⊗ₜ u₂),
        𝟙 (F.map₁ h) ≫ F.map₂ u₃)
    let β : q₀ ⟶ q₁ :=
      ((F.chiNat u₁ u₂).hom,
        (show
          (F.map₂ u₃ ≫ 𝟙 (F.map₁ h')) ⟶
            (𝟙 (F.map₁ h) ≫ F.map₂ u₃) from
          ((ρ_ (F.map₂ u₃)) ≪≫ (λ_ (F.map₂ u₃)).symm).hom))
    (squareTensorRight
      (G.mapSquare (F.chiNat u₁ u₂)) (G.map₂ (F.map₂ u₃))).hom ≫
        (omegaExpandChiSlideSourceRightCompare F G u₁ u₂ u₃).hom =
        (omegaExpandChiSlideSourceLeftCompare F G u₁ u₂ u₃).hom ≫
        (chiSrc G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)).map₂ β := by
  dsimp only
  let H₁ := G.homPf (F.obj a) (F.obj c)
  let H₂ := G.homPf (F.obj c) (F.obj d)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj c))
    (c := G.obj (F.obj d))
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let q := F.chiApp f' g'
  let p' := F.chiApp f g
  let q' := F.map₂ (u₁ ⊗ₜ u₂)
  let w := F.map₂ u₃
  let s := F.chiNat u₁ u₂
  let t := (ρ_ w) ≪≫ (λ_ w).symm
  let eL₂ :=
    H₂.mapComp w (𝟙 (F.map₁ h')) ≪≫
      whiskerLeftIso (H₂.map w) (H₂.mapId (F.map₁ h'))
  let eR₂ :=
    H₂.mapComp (𝟙 (F.map₁ h)) w ≪≫
      whiskerRightIso (H₂.mapId (F.map₁ h)) (H₂.map w)
  let eL := (H₁.mapComp p q).prod eL₂
  let eR := (H₁.mapComp p' q').prod eR₂
  let βG :
      (H₁.map (p ≫ q), H₂.map (w ≫ 𝟙 (F.map₁ h'))) ⟶
        (H₁.map (p' ≫ q'), H₂.map (𝟙 (F.map₁ h) ≫ w)) :=
    (H₁.map₂ s.hom, H₂.map₂ t.hom)
  let σ :=
    (H₁.mapSquare s).prod
      ((ρ_ (H₂.map w)) ≪≫ (λ_ (H₂.map w)).symm)
  have hPair : σ.hom = eL.inv ≫ βG ≫ eR.hom := by
    apply Prod.ext
    · dsimp only [σ, eL, eR, βG, p, q, p', q']
      unfold Pseudofunctor.mapSquare
      simp only [Iso.prod_hom, Iso.prod_inv, prod_comp,
        Iso.trans_hom, Iso.symm_hom,
        Pseudofunctor.map₂Iso_hom']
    · dsimp only [σ, eL, eR, βG, eL₂, eR₂, t]
      simp only [Iso.prod_hom, Iso.prod_inv, prod_comp,
        Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
        Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
        PrelaxFunctor.map₂_comp]
      rw [H₂.whiskerLeft_mapId_inv w]
      have hLeft := H₂.toLax.map₂_leftUnitor w
      change H₂.map₂ ((λ_ w).inv) =
        (λ_ (H₂.map w)).inv ≫
          ((H₂.mapId _).inv ▷ H₂.map w) ≫
          (H₂.mapComp (𝟙 _) w).inv at hLeft
      rw [hLeft]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id_assoc]
      rw [← H₂.map₂_comp_assoc (ρ_ w).inv (ρ_ w).hom]
      simp only [Iso.inv_hom_id, PrelaxFunctor.map₂_id,
        Category.id_comp, Bicategory.inv_hom_whiskerRight,
        Category.comp_id]
  let X :
      (H₁.obj (F.map₁ f ≫ F.map₁ g), H₂.obj (F.map₁ h)) ⟶
        (H₁.obj (F.map₁ (f' ≫ g')), H₂.obj (F.map₁ h')) :=
    (H₁.map p ≫ H₁.map q, H₂.map w ≫ 𝟙 (H₂.obj (F.map₁ h')))
  let Y :
      (H₁.obj (F.map₁ f ≫ F.map₁ g), H₂.obj (F.map₁ h)) ⟶
        (H₁.obj (F.map₁ (f' ≫ g')), H₂.obj (F.map₁ h')) :=
    (H₁.map p' ≫ H₁.map q', 𝟙 (H₂.obj (F.map₁ h)) ≫ H₂.map w)
  have hMapped := congrArg (fun z : X ⟶ Y => mU.map₂ z) hPair
  let cL := mU.mapComp
    (a := (H₁.obj (F.map₁ f ≫ F.map₁ g), H₂.obj (F.map₁ h)))
    (b := (H₁.obj (F.map₁ f' ≫ F.map₁ g'), H₂.obj (F.map₁ h')))
    (c := (H₁.obj (F.map₁ (f' ≫ g')), H₂.obj (F.map₁ h')))
    (H₁.map p, H₂.map w)
    (H₁.map q, 𝟙 (H₂.obj (F.map₁ h')))
  let cR := mU.mapComp
    (a := (H₁.obj (F.map₁ f ≫ F.map₁ g), H₂.obj (F.map₁ h)))
    (b := (H₁.obj (F.map₁ (f ≫ g)), H₂.obj (F.map₁ h)))
    (c := (H₁.obj (F.map₁ (f' ≫ g')), H₂.obj (F.map₁ h')))
    (H₁.map p', 𝟙 (H₂.obj (F.map₁ h)))
    (H₁.map q', H₂.map w)
  let R :
      (H₁.obj (F.map₁ f ≫ F.map₁ g), H₂.obj (F.map₁ h)) ⟶
        (H₁.obj (F.map₁ (f' ≫ g')), H₂.obj (F.map₁ h')) :=
    (H₁.map (p' ≫ q'), H₂.map (𝟙 (F.map₁ h) ≫ w))
  have hER := congrArg (fun z : R ⟶ R => mU.map₂ z) eR.hom_inv_id
  rw [mU.map₂_comp] at hER
  rw [mU.map₂_id R] at hER
  have hCtx := congrArg
    (fun z => cL.inv ≫ z ≫ mU.map₂ eR.inv) hMapped
  rw [mU.map₂_comp] at hCtx
  rw [mU.map₂_comp] at hCtx
  simp only [Category.assoc] at hCtx
  rw [hER] at hCtx
  rw [omegaExpandChiSlide_chiSrc_map₂_raw F G u₁ u₂ u₃]
  dsimp only [omegaExpandChiSlideSourceLeftCompare,
    omegaExpandChiSlideSourceRightCompare,
    TricategoryStruct.squareTensorRight, TrihomData.mapSquare]
  simp only [Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂_comp,
    Category.assoc, _root_.id]
  rw [Iso.hom_inv_id_assoc]
  simpa only [H₁, H₂, mU, p, q, p', q', w, s, t, eL₂, eR₂,
    eL, eR, βG, σ, X, Y, cL, cR, R, Pseudofunctor.mapSquare,
    map₂Iso_inv', Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂_comp, Category.assoc, Category.comp_id] using hCtx

private lemma omegaExpandChiSlide_chiTgt_map₂_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let q₀ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ≫ F.chiApp f' g',
        F.map₂ u₃ ≫ 𝟙 (F.map₁ h'))
    let q₁ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      (F.chiApp f g ≫ F.map₂ (u₁ ⊗ₜ u₂),
        𝟙 (F.map₁ h) ≫ F.map₂ u₃)
    let β : q₀ ⟶ q₁ :=
      ((F.chiNat u₁ u₂).hom,
        (show
          (F.map₂ u₃ ≫ 𝟙 (F.map₁ h')) ⟶
            (𝟙 (F.map₁ h) ≫ F.map₂ u₃) from
          ((ρ_ (F.map₂ u₃)) ≪≫ (λ_ (F.map₂ u₃)).symm).hom))
    (chiTgt G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)).map₂ β =
      (G.homPf (F.obj a) (F.obj d)).map₂
        ((TricategoryStruct.comp'
          (a := F.obj a) (b := F.obj c) (c := F.obj d)).map₂ β) := by
  dsimp only
  rfl

set_option backward.isDefEq.respectTransparency false in
private def omegaExpandChiSlideTargetLeftCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
    let q := F.chiApp f' g'
    let w := F.map₂ u₃
    G.map₂ ((p ≫ q) ⊗ₜ (w ≫ 𝟙 (F.map₁ h'))) ≅
      G.map₂ (p ⊗ₜ w) ≫ G.map₂ (q ▷ₜ F.map₁ h') := by
  dsimp only
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let q := F.chiApp f' g'
  let w := F.map₂ u₃
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj c) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cL := mT.mapComp
    (a := (F.map₁ f ≫ F.map₁ g, F.map₁ h))
    (b := (F.map₁ f' ≫ F.map₁ g', F.map₁ h'))
    (c := (F.map₁ (f' ≫ g'), F.map₁ h'))
    (p, w) (q, 𝟙 (F.map₁ h'))
  exact H.map₂Iso cL ≪≫
    H.mapComp (p ⊗ₜ w) (q ▷ₜ F.map₁ h')

set_option backward.isDefEq.respectTransparency false in
private def omegaExpandChiSlideTargetRightCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let p := F.chiApp f g
    let q := F.map₂ (u₁ ⊗ₜ u₂)
    let w := F.map₂ u₃
    G.map₂ ((p ≫ q) ⊗ₜ (𝟙 (F.map₁ h) ≫ w)) ≅
      G.map₂ (p ▷ₜ F.map₁ h) ≫ G.map₂ (q ⊗ₜ w) := by
  dsimp only
  let p := F.chiApp f g
  let q := F.map₂ (u₁ ⊗ₜ u₂)
  let w := F.map₂ u₃
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj c) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cR := mT.mapComp
    (a := (F.map₁ f ≫ F.map₁ g, F.map₁ h))
    (b := (F.map₁ (f ≫ g), F.map₁ h))
    (c := (F.map₁ (f' ≫ g'), F.map₁ h'))
    (p, 𝟙 (F.map₁ h)) (q, w)
  exact H.map₂Iso cR ≪≫
    H.mapComp (p ▷ₜ F.map₁ h) (q ⊗ₜ w)

set_option backward.isDefEq.respectTransparency false in
private lemma omegaExpandChiSlide_target_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let q₀ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ≫ F.chiApp f' g',
        F.map₂ u₃ ≫ 𝟙 (F.map₁ h'))
    let q₁ :
        (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
          (F.map₁ (f' ≫ g'), F.map₁ h') :=
      (F.chiApp f g ≫ F.map₂ (u₁ ⊗ₜ u₂),
        𝟙 (F.map₁ h) ≫ F.map₂ u₃)
    let β : q₀ ⟶ q₁ :=
      ((F.chiNat u₁ u₂).hom,
        (show
          (F.map₂ u₃ ≫ 𝟙 (F.map₁ h')) ⟶
            (𝟙 (F.map₁ h) ≫ F.map₂ u₃) from
          ((ρ_ (F.map₂ u₃)) ≪≫ (λ_ (F.map₂ u₃)).symm).hom))
    (omegaExpandChiSlideTargetLeftCompare F G u₁ u₂ u₃).hom ≫
        (G.mapSquare
          (squareTensorRight (F.chiNat u₁ u₂) (F.map₂ u₃))).hom =
      (chiTgt G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)).map₂ β ≫
        (omegaExpandChiSlideTargetRightCompare F G u₁ u₂ u₃).hom := by
  dsimp only
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let q := F.chiApp f' g'
  let w := F.map₂ u₃
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj c) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cL := mT.mapComp
    (a := (F.map₁ f ≫ F.map₁ g, F.map₁ h))
    (b := (F.map₁ f' ≫ F.map₁ g', F.map₁ h'))
    (c := (F.map₁ (f' ≫ g'), F.map₁ h'))
    (p, w) (q, 𝟙 (F.map₁ h'))
  rw [omegaExpandChiSlide_chiTgt_map₂_raw F G u₁ u₂ u₃]
  dsimp only [omegaExpandChiSlideTargetLeftCompare,
    omegaExpandChiSlideTargetRightCompare,
    TricategoryStruct.squareTensorRight, TrihomData.mapSquare]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.prod_hom, prod_Hom,
    Pseudofunctor.map₂Iso_hom',
    PrelaxFunctor.map₂_comp, Category.assoc,
    Iso.hom_inv_id_assoc, _root_.id]
  rw [← H.map₂_comp_assoc cL.hom cL.inv]
  simp only [Iso.hom_inv_id, PrelaxFunctor.map₂_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma omegaExpandChiSlide_q₀_comp
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
    let q := F.chiApp f' g'
    let w := F.map₂ u₃
    let r := squareTensorRight (F.chiNat u₁ u₂) w
    let j₁ := G.chiNatWhiskerRight q (F.map₁ h')
    let nTgt := Bicategory.twoFactorNaturalityIso
      (G.chiNat p w) (G.mapSquare r)
    ((omegaExpandChiSlideSourceLeftCompare F G u₁ u₂ u₃).hom ▷
        G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h')) ≫
        (G.chiNat (p ≫ q) (w ≫ 𝟙 (F.map₁ h'))).hom ≫
        (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
          ((omegaExpandChiSlideTargetLeftCompare F G u₁ u₂ u₃).hom ≫
            (G.mapSquare r).hom)) =
      (α_ _ _ _).hom ≫
        (((G.map₂ p ⊗ₜ G.map₂ w) ◁ j₁.hom) ≫ nTgt.hom) ≫
        (α_ _ _ _).hom := by
  dsimp only
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let q := F.chiApp f' g'
  let w := F.map₂ u₃
  let x :
      (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
        (F.map₁ f' ≫ F.map₁ g', F.map₁ h') :=
    (p, w)
  let y :
      (F.map₁ f' ≫ F.map₁ g', F.map₁ h') ⟶
        (F.map₁ (f' ≫ g'), F.map₁ h') :=
    (q, 𝟙 (F.map₁ h'))
  have hComp :=
    (G.chi (F.obj a) (F.obj c) (F.obj d)).hom.naturality_comp x y
  dsimp only [x, y] at hComp
  let r := squareTensorRight (F.chiNat u₁ u₂) w
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj c) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cL := mT.mapComp
    (a := (F.map₁ f ≫ F.map₁ g, F.map₁ h))
    (b := (F.map₁ f' ≫ F.map₁ g', F.map₁ h'))
    (c := (F.map₁ (f' ≫ g'), F.map₁ h'))
    (p, w) (q, 𝟙 (F.map₁ h'))
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj c))
    (c := G.obj (F.obj d))
  let eId :
      (G.map₂ q, 𝟙 (G.map₁ (F.map₁ h'))) ≅
        (G.map₂ q, G.map₂ (𝟙 (F.map₁ h'))) :=
    (Iso.refl (G.map₂ q)).prod (G.mapId₂ (F.map₁ h')).symm
  let fU :
      (G.map₁ (F.map₁ f ≫ F.map₁ g), G.map₁ (F.map₁ h)) ⟶
        (G.map₁ (F.map₁ f' ≫ F.map₁ g'), G.map₁ (F.map₁ h')) :=
    (G.map₂ p, G.map₂ w)
  let gU :
      (G.map₁ (F.map₁ f' ≫ F.map₁ g'), G.map₁ (F.map₁ h')) ⟶
        (G.map₁ (F.map₁ (f' ≫ g')), G.map₁ (F.map₁ h')) :=
    (G.map₂ q, 𝟙 (G.map₁ (F.map₁ h')))
  let hU :
      (G.map₁ (F.map₁ f' ≫ F.map₁ g'), G.map₁ (F.map₁ h')) ⟶
        (G.map₁ (F.map₁ (f' ≫ g')), G.map₁ (F.map₁ h')) :=
    (G.map₂ q, G.map₂ (𝟙 (F.map₁ h')))
  let k :
      (G.map₂ q ▷ₜ G.map₁ (F.map₁ h')) ≅
        (G.map₂ q ⊗ₜ G.map₂ (𝟙 (F.map₁ h'))) :=
    mU.map₂Iso eId
  have hSource :
      (omegaExpandChiSlideSourceLeftCompare F G u₁ u₂ u₃).hom ≫
          ((chiSrc G.obj G.homPf
            (F.obj a) (F.obj c) (F.obj d)).mapComp x y).hom =
        (G.map₂ p ⊗ₜ G.map₂ w) ◁ k.hom := by
    dsimp only [omegaExpandChiSlideSourceLeftCompare, eId, fU, gU, hU, k,
      p, q, w, x, y]
    simp only [Pseudofunctor.comp_mapComp_hom_component,
      Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, prod_comp, prod_Hom,
      Pseudofunctor.map₂Iso_hom', map₂Iso_inv',
      Bicategory.whiskerLeftIso_inv, Category.assoc, _root_.id]
    slice_lhs 2 3 =>
      change mU.map₂ _ ≫ mU.map₂ _
      rw [← mU.map₂_comp]
    simp only [prod_comp, prod_Hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    let zU : fU ≫ gU ⟶ fU ≫ hU :=
      (𝟙 (G.map₂ p ≫ G.map₂ q),
        G.map₂ w ◁ (G.mapId₂ (F.map₁ h')).inv)
    have hzU : zU = fU ◁ eId.hom := by
      apply Prod.ext
      · change 𝟙 (G.map₂ p ≫ G.map₂ q) =
          G.map₂ p ◁ 𝟙 (G.map₂ q)
        exact (Bicategory.whiskerLeft_id _ _).symm
      · rfl
    change
      (mU.mapComp fU gU).inv ≫ mU.map₂ zU ≫
          (mU.mapComp fU hU).hom =
        mU.map fU ◁ mU.map₂ eId.hom
    rw [hzU, mU.map₂_whisker_left]
    simp only [Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.whiskerLeft_comp] at hComp
  change
    (G.chiNat (p ≫ q) (w ≫ 𝟙 (F.map₁ h'))).hom ≫
        (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
          H.map₂ cL.hom) ≫
        (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
          (H.mapComp (p ⊗ₜ w) (q ▷ₜ F.map₁ h')).hom) = _ at hComp
  let tail := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
    (G.mapSquare r).hom
  have hCompTail := congrArg (fun z => z ≫ tail) hComp
  simp only [Category.assoc] at hCompTail
  simp only [Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.prodMap_map] at hCompTail
  dsimp only [omegaExpandChiSlideSourceLeftCompare,
    omegaExpandChiSlideTargetLeftCompare,
    TrihomData.chiNatWhiskerRight]
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Pseudofunctor.map₂Iso_hom',
    Category.assoc, _root_.id]
  rw [hCompTail]
  let appC := G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h')
  have hSourceApp := congrArg (fun z => z ▷ appC) hSource
  simp only [Bicategory.comp_whiskerRight] at hSourceApp
  dsimp only [omegaExpandChiSlideSourceLeftCompare] at hSourceApp
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
    Iso.trans_hom, Iso.symm_hom, _root_.id] at hSourceApp
  rw [← Category.assoc, hSourceApp]
  bicat_normalize

set_option backward.isDefEq.respectTransparency false in
private lemma omegaExpandChiSlide_q₁_comp
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let p := F.chiApp f g
    let q := F.map₂ (u₁ ⊗ₜ u₂)
    let w := F.map₂ u₃
    let s := F.chiNat u₁ u₂
    let nLead := squareTensorRight (G.mapSquare s) (G.map₂ w)
    let nSrc := Bicategory.twoFactorNaturalityIso nLead (G.chiNat q w)
    ((nLead.hom ≫
      (omegaExpandChiSlideSourceRightCompare F G u₁ u₂ u₃).hom) ▷
        G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h')) ≫
        (G.chiNat (p ≫ q) (𝟙 (F.map₁ h) ≫ w)).hom ≫
        (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
          (omegaExpandChiSlideTargetRightCompare F G u₁ u₂ u₃).hom) =
      (α_ _ _ _).hom ≫
        (nSrc.hom ≫
          (whiskerRightIso
            (G.chiNatWhiskerRight (F.chiApp f g) (F.map₁ h))
            (G.map₂
              (F.map₂ (u₁ ⊗ₜ u₂) ⊗ₜ F.map₂ u₃))).hom) ≫
      (α_ _ _ _).hom := by
  dsimp only
  let p := F.chiApp f g
  let q := F.map₂ (u₁ ⊗ₜ u₂)
  let w := F.map₂ u₃
  let x :
      (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
        (F.map₁ (f ≫ g), F.map₁ h) :=
    (p, 𝟙 (F.map₁ h))
  let y :
      (F.map₁ (f ≫ g), F.map₁ h) ⟶
        (F.map₁ (f' ≫ g'), F.map₁ h') :=
    (q, w)
  have hComp :=
    (G.chi (F.obj a) (F.obj c) (F.obj d)).hom.naturality_comp x y
  dsimp only [x, y] at hComp
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj c) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cR := mT.mapComp
    (a := (F.map₁ f ≫ F.map₁ g, F.map₁ h))
    (b := (F.map₁ (f ≫ g), F.map₁ h))
    (c := (F.map₁ (f' ≫ g'), F.map₁ h'))
    (p, 𝟙 (F.map₁ h)) (q, w)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj c))
    (c := G.obj (F.obj d))
  let eId :
      (G.map₂ p, 𝟙 (G.map₁ (F.map₁ h))) ≅
        (G.map₂ p, G.map₂ (𝟙 (F.map₁ h))) :=
    (Iso.refl (G.map₂ p)).prod (G.mapId₂ (F.map₁ h)).symm
  let fU :
      (G.map₁ (F.map₁ f ≫ F.map₁ g), G.map₁ (F.map₁ h)) ⟶
        (G.map₁ (F.map₁ (f ≫ g)), G.map₁ (F.map₁ h)) :=
    (G.map₂ p, 𝟙 (G.map₁ (F.map₁ h)))
  let hU :
      (G.map₁ (F.map₁ f ≫ F.map₁ g), G.map₁ (F.map₁ h)) ⟶
        (G.map₁ (F.map₁ (f ≫ g)), G.map₁ (F.map₁ h)) :=
    (G.map₂ p, G.map₂ (𝟙 (F.map₁ h)))
  let gU :
      (G.map₁ (F.map₁ (f ≫ g)), G.map₁ (F.map₁ h)) ⟶
        (G.map₁ (F.map₁ (f' ≫ g')), G.map₁ (F.map₁ h')) :=
    (G.map₂ q, G.map₂ w)
  have hSource :
      (omegaExpandChiSlideSourceRightCompare F G u₁ u₂ u₃).hom ≫
          ((chiSrc G.obj G.homPf
            (F.obj a) (F.obj c) (F.obj d)).mapComp x y).hom =
        mU.map₂ eId.hom ▷ mU.map gU := by
    dsimp only [omegaExpandChiSlideSourceRightCompare, eId, fU, hU, gU,
      p, q, w, x, y]
    simp only [Pseudofunctor.comp_mapComp_hom_component,
      Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, prod_comp, prod_Hom,
      map₂Iso_inv',
      Bicategory.whiskerRightIso_inv, Category.assoc, _root_.id]
    slice_lhs 2 3 =>
      change mU.map₂ _ ≫ mU.map₂ _
      rw [← mU.map₂_comp]
    simp only [prod_comp, prod_Hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    let zU : fU ≫ gU ⟶ hU ≫ gU :=
      (𝟙 (G.map₂ p ≫ G.map₂ q),
        (G.mapId₂ (F.map₁ h)).inv ▷ G.map₂ w)
    have hzU : zU = eId.hom ▷ gU := by
      apply Prod.ext
      · change 𝟙 (G.map₂ p ≫ G.map₂ q) =
          𝟙 (G.map₂ p) ▷ G.map₂ q
        exact (Bicategory.id_whiskerRight _ _).symm
      · rfl
    change
      (mU.mapComp fU gU).inv ≫ mU.map₂ zU ≫
          (mU.mapComp hU gU).hom =
        mU.map₂ eId.hom ▷ mU.map gU
    rw [hzU, mU.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.whiskerLeft_comp] at hComp
  change
    (G.chiNat (p ≫ q) (𝟙 (F.map₁ h) ≫ w)).hom ≫
        (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
          H.map₂ cR.hom) ≫
        (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h) ◁
          (H.mapComp (p ▷ₜ F.map₁ h) (q ⊗ₜ w)).hom) = _ at hComp
  let s := F.chiNat u₁ u₂
  let nLead := squareTensorRight (G.mapSquare s) (G.map₂ w)
  let appC := G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h')
  let head := ((nLead.hom ≫
    (omegaExpandChiSlideSourceRightCompare F G u₁ u₂ u₃).hom) ▷ appC)
  have hCompHead := congrArg (fun z => head ≫ z) hComp
  simp only [Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.prodMap_map] at hCompHead
  dsimp only [head, nLead, s, appC, H, cR, mT, p, q, w] at hCompHead
  dsimp only [omegaExpandChiSlideSourceRightCompare,
    omegaExpandChiSlideTargetRightCompare,
    TrihomData.chiNatWhiskerRight] at hCompHead ⊢
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Pseudofunctor.map₂Iso_hom',
    Category.assoc, _root_.id] at hCompHead ⊢
  rw [hCompHead]
  have hSourceApp := congrArg (fun z => z ▷ appC) hSource
  simp only [Bicategory.comp_whiskerRight] at hSourceApp
  dsimp only [omegaExpandChiSlideSourceRightCompare] at hSourceApp
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
    Iso.trans_hom, Iso.symm_hom, _root_.id] at hSourceApp
  bicat_rewrite using hSourceApp normalizing
    [Pseudofunctor.comp_mapComp_hom_component,
      Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
      Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.map₂Iso_hom', Bicategory.comp_whiskerRight,
      Category.assoc, _root_.id]
  let src := omegaExpandChiSlideSourceRightCompare F G u₁ u₂ u₃
  let M : mU.map fU ≫ mU.map gU ⟶ mU.map hU ≫ mU.map gU :=
    mU.map₂ eId.hom ▷ mU.map gU
  let srcW := whiskerRightIso src appC
  have hShell :
      (((nLead.hom ≫ src.hom) ▷ appC) ≫ ((src.inv ≫ M) ▷ appC)) =
        ((nLead.hom ≫ M) ▷ appC) := by
    simp only [Bicategory.comp_whiskerRight, Category.assoc]
    change
      (nLead.hom ▷ appC) ≫ srcW.hom ≫ srcW.inv ≫ (M ▷ appC) =
        (nLead.hom ▷ appC) ≫ (M ▷ appC)
    simp only [Iso.hom_inv_id_assoc]
  dsimp only [src, omegaExpandChiSlideSourceRightCompare] at hShell
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Pseudofunctor.map₂Iso_hom', map₂Iso_inv',
    Bicategory.comp_whiskerRight, Category.assoc, _root_.id] at hShell
  bicat_rewrite using hShell normalizing
    [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Pseudofunctor.map₂Iso_hom', map₂Iso_inv',
      Bicategory.comp_whiskerRight, Category.assoc, _root_.id]
  bicategory
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.comp_whiskerRight,
    Category.assoc]
  bicategory
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.comp_whiskerRight,
    Category.assoc]
  simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp]
  let κ : mU.map fU ⟶ mU.map hU := mU.map₂ eId.hom
  let ν := (G.chiNat q w).hom
  have hEx := (Bicategory.whisker_exchange κ ν).symm
  bicat_rewrite using hEx
  bicategory

private lemma omegaExpandChiSlide_middle
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
    let q := F.chiApp f' g'
    let p' := F.chiApp f g
    let q' := F.map₂ (u₁ ⊗ₜ u₂)
    let w := F.map₂ u₃
    let r := squareTensorRight (F.chiNat u₁ u₂) w
    let s := F.chiNat u₁ u₂
    let nLead := squareTensorRight (G.mapSquare s) (G.map₂ w)
    let nSrc := Bicategory.twoFactorNaturalityIso nLead (G.chiNat q' w)
    let nTgt := Bicategory.twoFactorNaturalityIso
      (G.chiNat p w) (G.mapSquare r)
    let j₀ := G.chiNatWhiskerRight p' (F.map₁ h)
    let j₁ := G.chiNatWhiskerRight q (F.map₁ h')
    (α_ _ _ _).hom ≫
        (nSrc.hom ≫
          (whiskerRightIso j₀ (G.map₂ (q' ⊗ₜ w))).hom) ≫
        (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫
        (((G.map₂ p ⊗ₜ G.map₂ w) ◁ j₁.hom) ≫ nTgt.hom) ≫
        (α_ _ _ _).hom := by
  dsimp only
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let q := F.chiApp f' g'
  let p' := F.chiApp f g
  let q' := F.map₂ (u₁ ⊗ₜ u₂)
  let w := F.map₂ u₃
  let r := squareTensorRight (F.chiNat u₁ u₂) w
  let s := F.chiNat u₁ u₂
  let q₀ :
      (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
        (F.map₁ (f' ≫ g'), F.map₁ h') :=
    (p ≫ q, w ≫ 𝟙 (F.map₁ h'))
  let q₁ :
      (F.map₁ f ≫ F.map₁ g, F.map₁ h) ⟶
        (F.map₁ (f' ≫ g'), F.map₁ h') :=
    (p' ≫ q', 𝟙 (F.map₁ h) ≫ w)
  let β : q₀ ⟶ q₁ :=
    ((F.chiNat u₁ u₂).hom,
      (show
        (w ≫ 𝟙 (F.map₁ h')) ⟶ (𝟙 (F.map₁ h) ≫ w) from
        ((ρ_ w) ≪≫ (λ_ w).symm).hom))
  let χS := chiSrc G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)
  let χT := chiTgt G.obj G.homPf (F.obj a) (F.obj c) (F.obj d)
  let appA := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let appC := G.chiApp (F.map₁ (f' ≫ g')) (F.map₁ h')
  let SL := omegaExpandChiSlideSourceLeftCompare F G u₁ u₂ u₃
  let SR := omegaExpandChiSlideSourceRightCompare F G u₁ u₂ u₃
  let TL := omegaExpandChiSlideTargetLeftCompare F G u₁ u₂ u₃
  let TR := omegaExpandChiSlideTargetRightCompare F G u₁ u₂ u₃
  let nLead := squareTensorRight (G.mapSquare s) (G.map₂ w)
  let nSrc := Bicategory.twoFactorNaturalityIso nLead (G.chiNat q' w)
  let nTgt := Bicategory.twoFactorNaturalityIso
    (G.chiNat p w) (G.mapSquare r)
  let n₀ := G.chiNat q₀.1 q₀.2
  let n₁ := G.chiNat q₁.1 q₁.2
  let j₀ := G.chiNatWhiskerRight p' (F.map₁ h)
  let j₁ := G.chiNatWhiskerRight q (F.map₁ h')
  have hSrc : nLead.hom ≫ SR.hom = SL.hom ≫ χS.map₂ β := by
    simpa only [p, q, p', q', w, s, q₀, q₁, β, χS, SL, SR, nLead] using
      omegaExpandChiSlide_source_face F G u₁ u₂ u₃
  have hNat :
      (χS.map₂ β ▷ appC) ≫ n₁.hom =
        n₀.hom ≫ (appA ◁ χT.map₂ β) := by
    simpa only [p, q, p', q', w, q₀, q₁, β, χS, χT,
      appA, appC, n₀, n₁] using
      omegaExpandChiSlide_naturality_naturality F G u₁ u₂ u₃
  have hTgt :
      TL.hom ≫ (G.mapSquare r).hom = χT.map₂ β ≫ TR.hom := by
    simpa only [p, q, p', q', w, r, q₀, q₁, β, χT, TL, TR] using
      omegaExpandChiSlide_target_face F G u₁ u₂ u₃
  have hSrcCtx := congrArg
    (fun z => (z ▷ appC) ≫ n₁.hom ≫ (appA ◁ TR.hom)) hSrc
  have hNatCtx := congrArg
    (fun z => (SL.hom ▷ appC) ≫ z ≫ (appA ◁ TR.hom)) hNat
  have hTgtCtx := congrArg
    (fun z => (SL.hom ▷ appC) ≫ n₀.hom ≫ (appA ◁ z)) hTgt.symm
  have hCore :
      ((nLead.hom ≫ SR.hom) ▷ appC) ≫ n₁.hom ≫
          (appA ◁ TR.hom) =
        (SL.hom ▷ appC) ≫ n₀.hom ≫
          (appA ◁ (TL.hom ≫ (G.mapSquare r).hom)) := by
    calc
      _ = ((SL.hom ≫ χS.map₂ β) ▷ appC) ≫ n₁.hom ≫
          (appA ◁ TR.hom) := by exact hSrcCtx
      _ = (SL.hom ▷ appC) ≫
          ((χS.map₂ β ▷ appC) ≫ n₁.hom) ≫
          (appA ◁ TR.hom) := by bicategory
      _ = (SL.hom ▷ appC) ≫
          (n₀.hom ≫ (appA ◁ χT.map₂ β)) ≫
          (appA ◁ TR.hom) := by exact hNatCtx
      _ = (SL.hom ▷ appC) ≫ n₀.hom ≫
          (appA ◁ (χT.map₂ β ≫ TR.hom)) := by bicategory
      _ = _ := by exact hTgtCtx
  have hQ₀ :
      (SL.hom ▷ appC) ≫ n₀.hom ≫
          (appA ◁ (TL.hom ≫ (G.mapSquare r).hom)) =
        (α_ _ _ _).hom ≫
          (((G.map₂ p ⊗ₜ G.map₂ w) ◁ j₁.hom) ≫ nTgt.hom) ≫
          (α_ _ _ _).hom := by
    simpa only [p, q, w, r, q₀, appA, appC, SL, TL, n₀, nTgt, j₁] using
      omegaExpandChiSlide_q₀_comp F G u₁ u₂ u₃
  have hQ₁ :
      ((nLead.hom ≫ SR.hom) ▷ appC) ≫ n₁.hom ≫
          (appA ◁ TR.hom) =
        (α_ _ _ _).hom ≫
          (nSrc.hom ≫
            (whiskerRightIso j₀ (G.map₂ (q' ⊗ₜ w))).hom) ≫
          (α_ _ _ _).hom := by
    simpa only [p', q', w, s, q₁, appA, appC, SR, TR,
      nLead, nSrc, n₁, j₀] using
      omegaExpandChiSlide_q₁_comp F G u₁ u₂ u₃
  exact hQ₁.symm.trans (hCore.trans hQ₀)

private lemma omegaExpandChiSlideStageRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandSlideSourceNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandChiSlideStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandChiSlideStageRaw F G f' g' h').hom) ≫
        (omegaExpandSlideTargetNat F G u₁ u₂ u₃).hom := by
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let q := F.chiApp f' g'
  let p' := F.chiApp f g
  let q' := F.map₂ (u₁ ⊗ₜ u₂)
  let w := F.map₂ u₃
  let r := squareTensorRight (F.chiNat u₁ u₂) w
  let s := F.chiNat u₁ u₂
  let nLead := squareTensorRight (G.mapSquare s) (G.map₂ w)
  let nSrc := Bicategory.twoFactorNaturalityIso nLead (G.chiNat q' w)
  let nTgt := Bicategory.twoFactorNaturalityIso
    (G.chiNat p w) (G.mapSquare r)
  let j₀ := G.chiNatWhiskerRight p' (F.map₁ h)
  let j₁ := G.chiNatWhiskerRight q (F.map₁ h')
  let X := G.map₂ p ⊗ₜ G.map₂ w
  let Y := G.map₂ (q' ⊗ₜ w)
  have hShell := omegaExpandChiSlide_middle F G u₁ u₂ u₃
  dsimp only at hShell
  have hJ :
      nSrc.hom ≫ (j₀.hom ▷ Y) =
        (X ◁ j₁.hom) ≫ nTgt.hom := by
    simp only [Bicategory.whiskerRightIso_hom] at hShell
    bicat_normalize using hShell
  let tail₀ :=
    G.map₂ (F.chiApp (f ≫ g) h) ≫ G.map₂ (F.map₂ (α_ₜ f g h))
  let tail₁ :=
    G.map₂ (F.chiApp (f' ≫ g') h') ≫ G.map₂ (F.map₂ (α_ₜ f' g' h'))
  let nTail := Bicategory.twoFactorNaturalityIso
    (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
    (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃)))
  let Z := G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
  have hTail :
      nTail.hom ≫ ((Iso.refl tail₀).hom ▷ Z) =
        (Y ◁ (Iso.refl tail₁).hom) ≫ nTail.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nTail.hom
  let inner₀ :=
    Bicategory.twoFactorComparisonIso j₀ (Iso.refl tail₀)
  let inner₁ :=
    Bicategory.twoFactorComparisonIso j₁ (Iso.refl tail₁)
  have hInner := Bicategory.twoFactorNaturalityIso_congr
    j₀ j₁ (Iso.refl tail₀) (Iso.refl tail₁)
    nSrc nTgt nTail nTail hJ hTail
  let t₀ :=
    G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let t₁ :=
    G.chiApp (F.map₁ f') (F.map₁ g') ▷ₜ G.map₁ (F.map₁ h')
  let nOuter := squareTensorRight
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let X₀ :=
    (G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
      G.map₂ (F.map₂ u₃)
  have hOuter :
      nOuter.hom ≫ ((Iso.refl t₀).hom ▷ X) =
        (X₀ ◁ (Iso.refl t₁).hom) ≫ nOuter.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nOuter.hom
  have hAll := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl t₀) (Iso.refl t₁)
    inner₀ inner₁
    nOuter nOuter
    (Bicategory.twoFactorNaturalityIso nSrc nTail)
    (Bicategory.twoFactorNaturalityIso nTgt nTail)
    hOuter hInner
  have hInner₀ :
      inner₀.hom = (whiskerRightIso j₀ tail₀).hom := by
    simp only [inner₀, Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id]
  have hInner₁ :
      inner₁.hom = (whiskerRightIso j₁ tail₁).hom := by
    simp only [inner₁, Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id]
  have hOuter₀ :
      (Bicategory.twoFactorComparisonIso (Iso.refl t₀) inner₀).hom =
        (omegaExpandChiSlideStageRaw F G f g h).hom := by
    simp only [omegaExpandChiSlideStageRaw,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp,
      hInner₀, t₀, j₀, tail₀, p']
  have hOuter₁ :
      (Bicategory.twoFactorComparisonIso (Iso.refl t₁) inner₁).hom =
        (omegaExpandChiSlideStageRaw F G f' g' h').hom := by
    simp only [omegaExpandChiSlideStageRaw,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp,
      hInner₁, t₁, j₁, tail₁, q]
  rw [hOuter₀, hOuter₁] at hAll
  have hSrcNat :
      omegaExpandSlideSourceNat F G u₁ u₂ u₃ =
        Bicategory.twoFactorNaturalityIso nOuter
          (Bicategory.twoFactorNaturalityIso nSrc nTail) := rfl
  have hTgtNat :
      omegaExpandSlideTargetNat F G u₁ u₂ u₃ =
        Bicategory.twoFactorNaturalityIso nOuter
          (Bicategory.twoFactorNaturalityIso nTgt nTail) := rfl
  rw [hSrcNat, hTgtNat]
  exact hAll

private lemma omegaExpandSlidePostStageRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandSlideTargetNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandSlidePostStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandSlidePostStageRaw F G f' g' h').hom) ≫
        (omegaMappedSrcFactor F G u₁ u₂ u₃).hom := by
  let t₀ :=
    G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let t₁ :=
    G.chiApp (F.map₁ f') (F.map₁ g') ▷ₜ G.map₁ (F.map₁ h')
  let a₀ := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let a₁ := G.chiApp (F.map₁ f' ≫ F.map₁ g') (F.map₁ h')
  let b₀ := G.map₂ (F.chiApp f g ▷ₜ F.map₁ h)
  let b₁ := G.map₂ (F.chiApp f' g' ▷ₜ F.map₁ h')
  let tail₀ :=
    G.map₂ (F.chiApp (f ≫ g) h) ≫ G.map₂ (F.map₂ (α_ₜ f g h))
  let tail₁ :=
    G.map₂ (F.chiApp (f' ≫ g') h') ≫ G.map₂ (F.map₂ (α_ₜ f' g' h'))
  let p := F.map₂ u₁ ⊗ₜ F.map₂ u₂
  let w := F.map₂ u₃
  let r := squareTensorRight (F.chiNat u₁ u₂) w
  let nT := squareTensorRight
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ w)
  let nA := G.chiNat p w
  let nB := G.mapSquare r
  let nTail := Bicategory.twoFactorNaturalityIso
    (G.mapSquare (F.chiNat (u₁ ⊗ₜ u₂) u₃))
    (G.mapSquare (F.mapSquare (assocNat u₁ u₂ u₃)))
  let nSource := Bicategory.twoFactorNaturalityIso nT
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso nA nB) nTail)
  let nMid := Bicategory.twoFactorNaturalityIso nT
    (Bicategory.twoFactorNaturalityIso nA
      (Bicategory.twoFactorNaturalityIso nB nTail))
  let nFinal := Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso nT nA)
    (Bicategory.twoFactorNaturalityIso nB nTail)
  let X₀ :=
    (G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
      G.map₂ (F.map₂ u₃)
  let X := G.map₂ p ⊗ₜ G.map₂ w
  let Z := G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
  let step1₀ := whiskerLeftIso t₀ (α_ a₀ b₀ tail₀)
  let step1₁ := whiskerLeftIso t₁ (α_ a₁ b₁ tail₁)
  have hInner := Bicategory.threeFactorReassocNaturality nA nB nTail
  have hT :
      nT.hom ≫ ((Iso.refl t₀).hom ▷ X) =
        (X₀ ◁ (Iso.refl t₁).hom) ≫ nT.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nT.hom
  have hFirstRaw := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl t₀) (Iso.refl t₁)
    (α_ a₀ b₀ tail₀) (α_ a₁ b₁ tail₁)
    nT nT
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso nA nB) nTail)
    (Bicategory.twoFactorNaturalityIso nA
      (Bicategory.twoFactorNaturalityIso nB nTail))
    hT hInner
  have hStep1₀ :
      (Bicategory.twoFactorComparisonIso
        (Iso.refl t₀) (α_ a₀ b₀ tail₀)).hom = step1₀.hom := by
    simp only [step1₀, Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp]
  have hStep1₁ :
      (Bicategory.twoFactorComparisonIso
        (Iso.refl t₁) (α_ a₁ b₁ tail₁)).hom = step1₁.hom := by
    simp only [step1₁, Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.id_whiskerRight, Category.id_comp]
  rw [hStep1₀, hStep1₁] at hFirstRaw
  let restNat := Bicategory.twoFactorNaturalityIso nB nTail
  let assoc₀ := α_ t₀ a₀ (b₀ ≫ tail₀)
  let assoc₁ := α_ t₁ a₁ (b₁ ≫ tail₁)
  have hForward := Bicategory.threeFactorReassocNaturality nT nA restNat
  have hSecond := Bicategory.isoNaturalityInv nFinal.hom nMid.hom
    assoc₀ assoc₁ hForward
  have hBoth := Bicategory.twoStepNaturality
    nSource.hom nMid.hom nFinal.hom
    step1₀.hom step1₁.hom assoc₀.inv assoc₁.inv
    hFirstRaw hSecond
  have hSourceNat :
      omegaExpandSlideTargetNat F G u₁ u₂ u₃ = nSource := rfl
  have hFinalNat :
      omegaMappedSrcFactor F G u₁ u₂ u₃ = nFinal := rfl
  have hStage₀ :
      (omegaExpandSlidePostStageRaw F G f g h).hom =
        step1₀.hom ≫ assoc₀.inv := rfl
  have hStage₁ :
      (omegaExpandSlidePostStageRaw F G f' g' h').hom =
        step1₁.hom ≫ assoc₁.inv := rfl
  rw [hSourceNat, hFinalNat, hStage₀, hStage₁]
  exact hBoth

private lemma omegaExpandSlideStageRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaExpandDistributedNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandSlideStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandSlideStageRaw F G f' g' h').hom) ≫
        (omegaMappedSrcFactor F G u₁ u₂ u₃).hom := by
  dsimp only [omegaExpandSlideStageRaw]
  exact Bicategory.threeStepNaturality
    (nA := (omegaExpandDistributedNat F G u₁ u₂ u₃).hom)
    (nB := (omegaExpandSlideSourceNat F G u₁ u₂ u₃).hom)
    (nC := (omegaExpandSlideTargetNat F G u₁ u₂ u₃).hom)
    (nD := (omegaMappedSrcFactor F G u₁ u₂ u₃).hom)
    (i₀ := (omegaExpandSlidePreStageRaw F G f g h).hom)
    (i₁ := (omegaExpandSlidePreStageRaw F G f' g' h').hom)
    (j₀ := (omegaExpandChiSlideStageRaw F G f g h).hom)
    (j₁ := (omegaExpandChiSlideStageRaw F G f' g' h').hom)
    (k₀ := (omegaExpandSlidePostStageRaw F G f g h).hom)
    (k₁ := (omegaExpandSlidePostStageRaw F G f' g' h').hom)
    (omegaExpandSlidePreStageRaw_naturality F G u₁ u₂ u₃)
    (omegaExpandChiSlideStageRaw_naturality F G u₁ u₂ u₃)
    (omegaExpandSlidePostStageRaw_naturality F G u₁ u₂ u₃)

private lemma omegaExpandMappedStage_naturality_raw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaCompSrcExpandedNat F G u₁ u₂ u₃).hom ≫
        ((omegaExpandMappedStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandMappedStageRaw F G f' g' h').hom) ≫
        (omegaMappedSrcFactor F G u₁ u₂ u₃).hom := by
  dsimp only [omegaExpandMappedStageRaw]
  exact Bicategory.twoStepNaturality
    (nA := (omegaCompSrcExpandedNat F G u₁ u₂ u₃).hom)
    (nB := (omegaExpandDistributedNat F G u₁ u₂ u₃).hom)
    (nC := (omegaMappedSrcFactor F G u₁ u₂ u₃).hom)
    (i₀ := (omegaExpandDistributeStageRaw F G f g h).hom)
    (i₁ := (omegaExpandDistributeStageRaw F G f' g' h').hom)
    (j₀ := (omegaExpandSlideStageRaw F G f g h).hom)
    (j₁ := (omegaExpandSlideStageRaw F G f' g' h').hom)
    (omegaExpandDistributeStageRaw_naturality F G u₁ u₂ u₃)
    (omegaExpandSlideStageRaw_naturality F G u₁ u₂ u₃)

private lemma omegaExpandMappedStage_naturality_transported
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (omegaCompSrcExpandedNatTransported F G u₁ u₂ u₃).hom ≫
        ((omegaExpandMappedStage F G f g h).hom ▷
          K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) =
      (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
          (omegaExpandMappedStage F G f' g' h').hom) ≫
        (omegaMappedSrcFactor F G u₁ u₂ u₃).hom := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  have hRaw := omegaExpandMappedStage_naturality_raw F G u₁ u₂ u₃
  have hNat :=
    omegaCompSrcExpandedNatTransported_hom_heq F G u₁ u₂ u₃
  have hStage := omegaExpandMappedStage_hom_heq F G f g h
  have hStage' := omegaExpandMappedStage_hom_heq F G f' g' h'
  have hMap :
      HEq (K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
        (G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) := by
    dsimp only [K, TrihomData.comp_map₂]
    exact HEq.rfl
  have hTriple :
      HEq ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃)
        ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) := by
    dsimp only [K, TrihomData.comp_map₂]
    exact HEq.rfl
  have hSrc : HEq (K.omegaSrc f g h) (omegaCompSrcExpanded F G f g h) :=
    heq_of_eq (compOmegaSrc_eq_expanded F G f g h)
  have hSrc' :
      HEq (K.omegaSrc f' g' h') (omegaCompSrcExpanded F G f' g' h') :=
    heq_of_eq (compOmegaSrc_eq_expanded F G f' g' h')
  let P := omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h
  let P' := omegaPrefixSrc F G f' g' h' ≫ omegaMappedSrc F G f' g' h'
  have hNatSrc :
      HEq (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
          K.omegaSrc f' g' h')
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ≫ omegaCompSrcExpanded F G f' g' h') :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hTriple) (eq_of_heq hSrc'))
  have hNatMid :
      HEq (K.omegaSrc f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
        (omegaCompSrcExpanded F G f g h ≫
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hSrc) (eq_of_heq hMap))
  have hStageTgt :
      HEq (P ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
        (P ≫ G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) :=
    heq_of_eq (congrArg (fun z => P ≫ z) (eq_of_heq hMap))
  have hBeforeMid :
      HEq (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫ P')
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ≫ P') :=
    heq_of_eq (congrArg (fun z => z ≫ P') (eq_of_heq hTriple))
  have hStageRight :
      HEq ((omegaExpandMappedStage F G f g h).hom ▷
          K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
        ((omegaExpandMappedStageRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) := by
    apply Bicategory.whiskerRightCell_heq rfl rfl rfl
    · exact hSrc
    · exact HEq.rfl
    · exact hStage
    · exact hMap
  have hStageLeft :
      HEq (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
          (omegaExpandMappedStage F G f' g' h').hom)
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandMappedStageRaw F G f' g' h').hom) := by
    apply Bicategory.whiskerLeftCell_heq rfl rfl rfl
    · exact hTriple
    · exact hSrc'
    · exact HEq.rfl
    · exact hStage'
  have hLeft :
      HEq ((omegaCompSrcExpandedNatTransported F G u₁ u₂ u₃).hom ≫
          ((omegaExpandMappedStage F G f g h).hom ▷
            K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))))
        ((omegaCompSrcExpandedNat F G u₁ u₂ u₃).hom ≫
          ((omegaExpandMappedStageRaw F G f g h).hom ▷
            G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))))) := by
    apply CategoryTheory.heq_comp (eq_of_heq hNatSrc) (eq_of_heq hNatMid)
      (eq_of_heq hStageTgt)
    · exact hNat
    · exact hStageRight
  have hRight :
      HEq ((((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
          (omegaExpandMappedStage F G f' g' h').hom) ≫
          (omegaMappedSrcFactor F G u₁ u₂ u₃).hom)
        ((((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaExpandMappedStageRaw F G f' g' h').hom) ≫
          (omegaMappedSrcFactor F G u₁ u₂ u₃).hom) := by
    apply CategoryTheory.heq_comp (eq_of_heq hNatSrc) (eq_of_heq hBeforeMid)
      (eq_of_heq hStageTgt)
    · exact hStageLeft
    · exact HEq.rfl
  apply eq_of_heq
  exact hLeft.trans ((heq_of_eq hRaw).trans hRight.symm)

set_option backward.isDefEq.respectTransparency false in
private lemma omegaExpandMappedStage_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.omegaSrcNat u₁ u₂ u₃ ≫
        ((omegaExpandMappedStage F G f g h).hom ▷
          K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) =
      ((((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃)) ◁
          (omegaExpandMappedStage F G f' g' h').hom) ≫
        (omegaMappedSrcFactor F G u₁ u₂ u₃).hom := by
  dsimp only
  rw [compOmegaSrcNat_eq_transported F G u₁ u₂ u₃]
  exact omegaExpandMappedStage_naturality_transported F G u₁ u₂ u₃

private def omegaExpandSlidePreCoherent (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandDistributed F G f g h ≅
      omegaExpandSlideSource F G f g h := by
  dsimp only [omegaExpandDistributed, omegaExpandSlideSource]
  exact bicategoricalIso _ _

private def omegaExpandSlidePostCoherent (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandSlideTarget F G f g h ≅
      omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h := by
  dsimp only [omegaExpandSlideTarget, omegaPrefixSrc, omegaMappedSrc]
  exact bicategoricalIso _ _

set_option backward.isDefEq.respectTransparency false in
private lemma omegaExpandSlidePreCoherent_hom
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (omegaExpandSlidePreCoherent F G f g h).hom =
      (omegaExpandSlidePreStageRaw F G f g h).hom := by
  dsimp only [omegaExpandSlidePreCoherent, omegaExpandSlidePreStageRaw,
    omegaExpandSlidePreStep1, omegaExpandSlidePreStep2,
    omegaExpandSlidePreStep3, omegaExpandSlidePreStep4,
    bicategoricalIso, BicategoricalCoherence.iso]
  simp only [_root_.id]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.id_whiskerRight, Category.comp_id, Category.assoc]
  bicategory

set_option backward.isDefEq.respectTransparency false in
private lemma omegaExpandSlidePostCoherent_hom
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (omegaExpandSlidePostCoherent F G f g h).hom =
      (omegaExpandSlidePostStageRaw F G f g h).hom := by
  dsimp only [omegaExpandSlidePostCoherent, omegaExpandSlidePostStageRaw,
    bicategoricalIso, BicategoricalCoherence.iso]
  simp only [_root_.id]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.id_whiskerRight, Category.comp_id]

private def omegaExpandSlideStageCoherent (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaExpandDistributed F G f g h ≅
      omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h :=
  (omegaExpandSlidePreCoherent F G f g h ≪≫
    omegaExpandChiSlideStageRaw F G f g h) ≪≫
    omegaExpandSlidePostCoherent F G f g h

private lemma omegaExpandSlideStageCoherent_hom
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (omegaExpandSlideStageCoherent F G f g h).hom =
      (omegaExpandSlideStageRaw F G f g h).hom := by
  dsimp only [omegaExpandSlideStageCoherent, omegaExpandSlideStageRaw]
  simp only [Iso.trans_hom, omegaExpandSlidePreCoherent_hom,
    omegaExpandSlidePostCoherent_hom]

private def omegaExpandMergeStageRaw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫ omegaMappedSrc F G f g h ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) :=
  whiskerLeftIso (omegaPrefixSrc F G f g h)
    (G.mapComp₃ (F.chiApp f g ▷ₜ F.map₁ h)
      (F.chiApp (f ≫ g) h) (F.map₂ (α_ₜ f g h))).symm

private lemma omegaExpandMergeStageRaw_hom
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (omegaExpandMergeStageRaw F G f g h).hom =
      (omegaSrcCollapse F G f g h).hom := by
  dsimp only [omegaExpandMergeStageRaw, omegaSrcCollapse, omegaSrcSplit]
  simp only [Bicategory.twoFactorComparisonIso, Iso.trans_hom,
    Iso.refl_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.id_whiskerRight,
    Category.id_comp]

private def compOmegaExpandRawSpelling (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaCompSrcExpanded F G f g h ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) := by
  let t₁ := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let m₁ := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂ := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let g₂' := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let n₁ := G.map₂ (F.chiApp f g ▷ₜ F.map₁ h)
  let m₂ := G.map₂ (F.chiApp (f ≫ g) h)
  let m₃ := G.map₂ (F.map₂ (α_ₜ f g h))
  have s₁ : omegaCompSrcExpanded F G f g h ≅
      ((t₁ ≫ m₁) ≫ (g₂ ≫ m₂)) ≫ m₃ :=
    Bicategory.twoFactorComparisonIso
      (whiskerRightComp (G.chiApp (F.map₁ f) (F.map₁ g))
        (G.map₂ (F.chiApp f g)) (G.map₁ (F.map₁ h)))
      (Iso.refl _) ≪≫
    (α_ (t₁ ≫ m₁) (g₂ ≫ m₂) m₃).symm
  have s₂ : ((t₁ ≫ m₁) ≫ (g₂ ≫ m₂)) ≫ m₃ ≅
      (t₁ ≫ g₂') ≫ (n₁ ≫ (m₂ ≫ m₃)) := by
    refine bicategoricalIso _ _ ≪≫
      whiskerLeftIso t₁
        (whiskerRightIso (G.chiNatWhiskerRight (F.chiApp f g) (F.map₁ h))
          (m₂ ≫ m₃)) ≪≫
      bicategoricalIso _ _
  have s₃ : (t₁ ≫ g₂') ≫ (n₁ ≫ (m₂ ≫ m₃)) ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) :=
    whiskerLeftIso (t₁ ≫ g₂')
      (G.mapComp₃ (F.chiApp f g ▷ₜ F.map₁ h)
        (F.chiApp (f ≫ g) h) (F.map₂ (α_ₜ f g h))).symm
  exact s₁ ≪≫ s₂ ≪≫ s₃

set_option backward.isDefEq.respectTransparency false in
private lemma compOmegaExpandRawSpelling_hom (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compOmegaExpandRawSpelling F G f g h).hom =
      (omegaExpandMappedStageRaw F G f g h).hom ≫
        (omegaSrcCollapse F G f g h).hom := by
  let t := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let m := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let a := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let a' := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let b := G.map₂ (F.chiApp f g ▷ₜ F.map₁ h)
  let c := G.map₂ (F.chiApp (f ≫ g) h)
  let d := G.map₂ (F.map₂ (α_ₜ f g h))
  let P₀ := ((t ≫ m) ≫ (a ≫ c)) ≫ d
  let P₁ := t ≫ ((m ≫ a) ≫ (c ≫ d))
  let Q₀ := t ≫ ((a' ≫ b) ≫ (c ≫ d))
  let Q₁ := (t ≫ a') ≫ (b ≫ (c ≫ d))
  let preLiteral : P₀ ≅ P₁ := by
    dsimp only [P₀, P₁, omegaExpandDistributed, omegaExpandSlideSource]
    exact bicategoricalIso _ _
  let postLiteral : Q₀ ≅ Q₁ := by
    dsimp only [Q₀, Q₁, omegaExpandSlideTarget, omegaPrefixSrc,
      omegaMappedSrc]
    exact bicategoricalIso _ _
  let chi := omegaExpandChiSlideStageRaw F G f g h
  let slideLiteral := (preLiteral ≪≫ chi) ≪≫ postLiteral
  let dist := omegaExpandDistributeStageRaw F G f g h
  let merge := omegaExpandMergeStageRaw F G f g h
  let mergeLiteral : Q₁ ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) :=
    whiskerLeftIso (t ≫ a')
      (G.mapComp₃ (F.chiApp f g ▷ₜ F.map₁ h)
        (F.chiApp (f ≫ g) h) (F.map₂ (α_ₜ f g h))).symm
  have hPreLiteral :
      preLiteral.hom = (omegaExpandSlidePreStageRaw F G f g h).hom := by
    simpa only [preLiteral, P₀, P₁, t, m, a, c, d,
      omegaExpandSlidePreCoherent, omegaExpandDistributed,
      omegaExpandSlideSource, _root_.id] using
        omegaExpandSlidePreCoherent_hom F G f g h
  have hPostLiteral :
      postLiteral.hom = (omegaExpandSlidePostStageRaw F G f g h).hom := by
    simpa only [postLiteral, Q₀, Q₁, t, a', b, c, d,
      omegaExpandSlidePostCoherent, omegaExpandSlideTarget,
      omegaPrefixSrc, omegaMappedSrc, _root_.id] using
        omegaExpandSlidePostCoherent_hom F G f g h
  have hSlideLiteralRaw :
      slideLiteral.hom = (omegaExpandSlideStageRaw F G f g h).hom := by
    calc
      _ = (preLiteral.hom ≫ chi.hom) ≫ postLiteral.hom := by
        simp only [slideLiteral, Iso.trans_hom]
      _ = ((omegaExpandSlidePreStageRaw F G f g h).hom ≫ chi.hom) ≫
          (omegaExpandSlidePostStageRaw F G f g h).hom := by
        rw [hPreLiteral, hPostLiteral]
      _ = _ := by
        simp only [chi, omegaExpandSlideStageRaw, Iso.trans_hom]
  have hSlideLiteral :
      slideLiteral.hom = (omegaExpandSlideStageCoherent F G f g h).hom :=
    hSlideLiteralRaw.trans
      (omegaExpandSlideStageCoherent_hom F G f g h).symm
  have hMergeLiteral : mergeLiteral.hom = merge.hom := by
    simp only [mergeLiteral, Q₁, t, a', merge, omegaExpandMergeStageRaw,
      omegaPrefixSrc, omegaMappedSrc]
  have hDirect :
      (compOmegaExpandRawSpelling F G f g h).hom =
        dist.hom ≫ slideLiteral.hom ≫ mergeLiteral.hom := by
    dsimp only [compOmegaExpandRawSpelling, dist, slideLiteral, preLiteral,
      postLiteral, chi, mergeLiteral, P₀, P₁, Q₀, Q₁,
      t, m, a, a', b, c, d,
      omegaExpandDistributeStageRaw, omegaExpandWhiskerStageRaw,
      omegaExpandReassocStageRaw, omegaExpandChiSlideStageRaw,
      omegaExpandMergeStageRaw,
      bicategoricalIso, BicategoricalCoherence.iso]
    simp only [_root_.id, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
      Bicategory.twoFactorComparisonIso, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  have hTarget :
      (((omegaExpandDistributeStageRaw F G f g h ≪≫
        omegaExpandSlideStageCoherent F G f g h) ≪≫
        omegaExpandMergeStageRaw F G f g h)).hom =
          dist.hom ≫ (omegaExpandSlideStageCoherent F G f g h).hom ≫
            merge.hom := by
    simp only [dist, merge, Iso.trans_hom, Category.assoc]
  have hSlideContext := congrArg
    (fun z => dist.hom ≫ z ≫ mergeLiteral.hom) hSlideLiteral
  have hMergeContext := congrArg
    (fun z => dist.hom ≫
      (omegaExpandSlideStageCoherent F G f g h).hom ≫ z) hMergeLiteral
  have hSpelling :
      (compOmegaExpandRawSpelling F G f g h).hom =
        (((omegaExpandDistributeStageRaw F G f g h ≪≫
          omegaExpandSlideStageCoherent F G f g h) ≪≫
          omegaExpandMergeStageRaw F G f g h)).hom := by
    exact hDirect.trans
      (hSlideContext.trans (hMergeContext.trans hTarget.symm))
  rw [hSpelling]
  dsimp only [omegaExpandMappedStageRaw]
  simp only [Iso.trans_hom, omegaExpandSlideStageCoherent_hom,
    omegaExpandMergeStageRaw_hom, Category.assoc]

private lemma compOmegaExpand_heq_raw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (compOmegaExpand F G f g h)
      (compOmegaExpandRawSpelling F G f g h) := by
  unfold compOmegaExpand
  let n := compOmegaExpandRawSpelling F G f g h
  let Y := omegaCompSrcExpanded F G f g h
  let Y' := (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h
  let Z := omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h)
  have hY : Y = Y' := (compOmegaSrc_eq_expanded F G f g h).symm
  have hType : (Y ≅ Z) = (Y' ≅ Z) := by
    rw [hY]
    rfl
  change HEq (cast hType n) n
  exact cast_heq _ _

private lemma compOmegaExpand_hom_heq_raw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (compOmegaExpand F G f g h).hom
      (compOmegaExpandRawSpelling F G f g h).hom := by
  exact CategoryTheory.heq_iso_hom
    (compOmegaSrc_eq_expanded F G f g h) rfl
    (compOmegaExpand_heq_raw F G f g h)

private lemma compOmegaExpand_hom (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compOmegaExpand F G f g h).hom =
      (omegaExpandMappedStage F G f g h).hom ≫
        (omegaSrcCollapse F G f g h).hom := by
  have hPublicRaw := compOmegaExpand_hom_heq_raw F G f g h
  have hRaw := compOmegaExpandRawSpelling_hom F G f g h
  have hStage := omegaExpandMappedStage_hom_heq F G f g h
  have hRhs :
      HEq ((omegaExpandMappedStage F G f g h).hom ≫
          (omegaSrcCollapse F G f g h).hom)
        ((omegaExpandMappedStageRaw F G f g h).hom ≫
          (omegaSrcCollapse F G f g h).hom) := by
    apply CategoryTheory.heq_comp (compOmegaSrc_eq_expanded F G f g h) rfl rfl
    · exact hStage
    · exact HEq.rfl
  apply eq_of_heq
  exact hPublicRaw.trans ((heq_of_eq hRaw).trans hRhs.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Expand naturality: `K.omegaSrcNat` commutes with `compOmegaExpand`. -/
private lemma omegaExpand_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.omegaSrcNat u₁ u₂ u₃ ≫
        ((compOmegaExpand F G f g h).hom ▷ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) =
      ((((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃)) ◁
          (compOmegaExpand F G f' g' h').hom) ≫
        (omegaSrcFactor F G u₁ u₂ u₃).hom := by
  dsimp only
  rw! [compOmegaExpand_hom F G f g h, compOmegaExpand_hom F G f' g' h']
  exact Bicategory.twoStepNaturality
    (nA := (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrcNat u₁ u₂ u₃)
    (nB := (omegaMappedSrcFactor F G u₁ u₂ u₃).hom)
    (nC := (omegaSrcFactor F G u₁ u₂ u₃).hom)
    (i₀ := (omegaExpandMappedStage F G f g h).hom)
    (i₁ := (omegaExpandMappedStage F G f' g' h').hom)
    (j₀ := (omegaSrcCollapse F G f g h).hom)
    (j₁ := (omegaSrcCollapse F G f' g' h').hom)
    (omegaExpandMappedStage_naturality F G u₁ u₂ u₃)
    (omegaSrcCollapse_naturality F G u₁ u₂ u₃)

private def omegaAfterFNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        (omegaPrefixSrc F G f' g' h' ≫ G.map₂ (F.omegaTgt f' g' h')) ≅
      (omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaTgt f g h)) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (G.mapSquare (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃))

private def omegaMapFStage (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaTgt f g h) :=
  whiskerLeftIso (omegaPrefixSrc F G f g h) (G.map₃Iso (F.omega f g h))

private lemma omegaMapFStage_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaSrcFactor F G u₁ u₂ u₃).hom ≫
        ((omegaMapFStage F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁ (omegaMapFStage F G f' g' h').hom) ≫
        (omegaAfterFNat F G u₁ u₂ u₃).hom := by
  have hPrefix :
      (omegaPrefixSrcNat F G u₁ u₂ u₃).hom ≫
          ((Iso.refl (omegaPrefixSrc F G f g h)).hom ▷
            G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃)) =
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
            G.map₂ (F.map₂ u₃)) ◁
            (Iso.refl (omegaPrefixSrc F G f' g' h')).hom) ≫
          (omegaPrefixSrcNat F G u₁ u₂ u₃).hom := by
    simp
  have h := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl (omegaPrefixSrc F G f g h))
    (Iso.refl (omegaPrefixSrc F G f' g' h'))
    (G.map₃Iso (F.omega f g h)) (G.map₃Iso (F.omega f' g' h'))
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (G.mapSquare (TrihomData.omegaSrcNatIso F.toTrihomData u₁ u₂ u₃))
    (G.mapSquare (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃))
    hPrefix (mapSquare_omega_naturality F G u₁ u₂ u₃)
  simpa only [omegaSrcFactor, omegaAfterFNat, omegaMapFStage,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Category.id_comp] using h

private def omegaMappedTgtNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ≫
        (G.map₂ (α_ₜ (F.map₁ f') (F.map₁ g') (F.map₁ h')) ≫
          (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
            G.map₂ (F.chiApp f' (g' ≫ h')))) ≅
      (G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)) ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h)))) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (G.mapSquare (assocNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (G.mapSquare (squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃)))
      (G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃))))

private def omegaAfterSplitNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        (omegaPrefixSrc F G f' g' h' ≫
          (G.map₂ (α_ₜ (F.map₁ f') (F.map₁ g') (F.map₁ h')) ≫
            (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
              G.map₂ (F.chiApp f' (g' ≫ h'))))) ≅
      (omegaPrefixSrc F G f g h ≫
        (G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)) ≫
          (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
            G.map₂ (F.chiApp f (g ≫ h))))) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (omegaMappedTgtNat F G u₁ u₂ u₃)

private def omegaTgtSplit (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    G.map₂ (F.omegaTgt f g h) ≅
      G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)) ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) :=
  G.mapComp₃ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))
    (F.map₁ f ◁ₜ F.chiApp g h) (F.chiApp f (g ≫ h))

private lemma omegaTgtSplit_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (G.mapSquare (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃)).hom ≫
        ((omegaTgtSplit F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃) ◁
          (omegaTgtSplit F G f' g' h').hom) ≫
        (omegaMappedTgtNat F G u₁ u₂ u₃).hom := by
  exact Pseudofunctor.map_threeFactorNaturalityIso
    (G.homPf (F.obj a) (F.obj d))
    (assocNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃))
    (squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃))
    (F.chiNat u₁ (u₂ ⊗ₜ u₃))

private def omegaMapSplitStage (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaTgt f g h) ≅
      omegaPrefixSrc F G f g h ≫
        (G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)) ≫
          (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
            G.map₂ (F.chiApp f (g ≫ h)))) :=
  whiskerLeftIso (omegaPrefixSrc F G f g h) (omegaTgtSplit F G f g h)

private lemma omegaMapSplitStage_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaAfterFNat F G u₁ u₂ u₃).hom ≫
        ((omegaMapSplitStage F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁ (omegaMapSplitStage F G f' g' h').hom) ≫
        (omegaAfterSplitNat F G u₁ u₂ u₃).hom := by
  have hPrefix :
      (omegaPrefixSrcNat F G u₁ u₂ u₃).hom ≫
          ((Iso.refl (omegaPrefixSrc F G f g h)).hom ▷
            G.map₂ ((F.map₂ u₁ ⊗ₜ F.map₂ u₂) ⊗ₜ F.map₂ u₃)) =
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
            G.map₂ (F.map₂ u₃)) ◁
            (Iso.refl (omegaPrefixSrc F G f' g' h')).hom) ≫
          (omegaPrefixSrcNat F G u₁ u₂ u₃).hom := by
    simp
  have h := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl (omegaPrefixSrc F G f g h))
    (Iso.refl (omegaPrefixSrc F G f' g' h'))
    (omegaTgtSplit F G f g h) (omegaTgtSplit F G f' g' h')
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (G.mapSquare (TrihomData.omegaTgtNatIso F.toTrihomData u₁ u₂ u₃))
    (omegaMappedTgtNat F G u₁ u₂ u₃)
    hPrefix (omegaTgtSplit_naturality F G u₁ u₂ u₃)
  simpa only [omegaAfterFNat, omegaAfterSplitNat, omegaMapSplitStage,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Category.id_comp] using h

private def omegaPrefixAssocNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        (omegaPrefixSrc F G f' g' h' ≫
          G.map₂ (α_ₜ (F.map₁ f') (F.map₁ g') (F.map₁ h'))) ≅
      (omegaPrefixSrc F G f g h ≫
        G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))) ≫
        G.map₂ (F.map₂ u₁ ⊗ₜ (F.map₂ u₂ ⊗ₜ F.map₂ u₃)) :=
  Bicategory.twoFactorNaturalityIso
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (G.mapSquare (assocNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)))

private def omegaTailNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    G.map₂ (F.map₂ u₁ ⊗ₜ (F.map₂ u₂ ⊗ₜ F.map₂ u₃)) ≫
        (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
          G.map₂ (F.chiApp f' (g' ≫ h'))) ≅
      (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
        G.map₂ (F.chiApp f (g ≫ h))) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (G.mapSquare (squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃)))
    (G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃)))

private def omegaAfterReassocNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ≫
        ((omegaPrefixSrc F G f' g' h' ≫
          G.map₂ (α_ₜ (F.map₁ f') (F.map₁ g') (F.map₁ h'))) ≫
          (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
            G.map₂ (F.chiApp f' (g' ≫ h')))) ≅
      ((omegaPrefixSrc F G f g h ≫
        G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))) ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h)))) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (omegaPrefixAssocNat F G u₁ u₂ u₃)
    (omegaTailNat F G u₁ u₂ u₃)

private def omegaReassocStage (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫
        (G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)) ≫
          (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
            G.map₂ (F.chiApp f (g ≫ h)))) ≅
      (omegaPrefixSrc F G f g h ≫
        G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))) ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) :=
  (α_ (omegaPrefixSrc F G f g h)
    (G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)))
    (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
      G.map₂ (F.chiApp f (g ≫ h)))).symm

private lemma omegaReassocStage_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaAfterSplitNat F G u₁ u₂ u₃).hom ≫
        ((omegaReassocStage F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁ (omegaReassocStage F G f' g' h').hom) ≫
        (omegaAfterReassocNat F G u₁ u₂ u₃).hom := by
  exact Bicategory.twoFactorNaturalityIso_assoc
    (omegaPrefixSrcNat F G u₁ u₂ u₃)
    (G.mapSquare (assocNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)))
    (omegaTailNat F G u₁ u₂ u₃)

private def omegaPrefixConvertStage (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫
        G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)) ≅
      omegaPrefixTgt F G f g h :=
  (α_ (G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h))
      (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h))
      (G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)))) ≪≫
    G.omega (F.map₁ f) (F.map₁ g) (F.map₁ h)

private lemma omegaPrefixConvertStage_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaPrefixAssocNat F G u₁ u₂ u₃).hom ≫
        ((omegaPrefixConvertStage F G f g h).hom ▷
          G.map₂ (F.map₂ u₁ ⊗ₜ (F.map₂ u₂ ⊗ₜ F.map₂ u₃))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaPrefixConvertStage F G f' g' h').hom) ≫
        (omegaPrefixTgtNat F G u₁ u₂ u₃).hom := by
  let n₁ := squareTensorRight
    (G.chiNat (F.map₂ u₁) (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let n₂ := G.chiNat (F.map₂ u₁ ⊗ₜ F.map₂ u₂) (F.map₂ u₃)
  let n₃ := G.mapSquare
    (assocNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃))
  let a₀ := α_ (G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h))
    (G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h))
    (G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h)))
  let a₁ := α_ (G.chiApp (F.map₁ f') (F.map₁ g') ▷ₜ G.map₁ (F.map₁ h'))
    (G.chiApp (F.map₁ f' ≫ F.map₁ g') (F.map₁ h'))
    (G.map₂ (α_ₜ (F.map₁ f') (F.map₁ g') (F.map₁ h')))
  have hAssocRaw := Bicategory.threeFactorReassocNaturality n₁ n₂ n₃
  have hAssoc :
      (omegaPrefixAssocNat F G u₁ u₂ u₃).hom ≫
          (a₀.hom ▷ G.map₂ (F.map₂ u₁ ⊗ₜ (F.map₂ u₂ ⊗ₜ F.map₂ u₃))) =
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
            G.map₂ (F.map₂ u₃)) ◁ a₁.hom) ≫
          (TrihomData.omegaSrcNatIso G.toTrihomData (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)).hom := by
    simpa only [omegaPrefixAssocNat, omegaPrefixSrcNat, omegaPrefixSrc,
      TrihomData.omegaSrcNatIso, n₁, n₂, n₃, a₀, a₁] using hAssocRaw
  have hTgt : (omegaPrefixTgtNat F G u₁ u₂ u₃).hom =
      G.omegaTgtNat (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃) := by
    change (TrihomData.omegaTgtNatIso G.toTrihomData (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)).hom = _
    exact TrihomData.omegaTgtNatIso_hom G.toTrihomData (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)
  let ω₀ := G.omega (F.map₁ f) (F.map₁ g) (F.map₁ h)
  let ω₁ := G.omega (F.map₁ f') (F.map₁ g') (F.map₁ h')
  have hOmega :
      (TrihomData.omegaSrcNatIso G.toTrihomData (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)).hom ≫
          (ω₀.hom ▷ G.map₂ (F.map₂ u₁ ⊗ₜ (F.map₂ u₂ ⊗ₜ F.map₂ u₃))) =
        (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁ ω₁.hom) ≫
          (omegaPrefixTgtNat F G u₁ u₂ u₃).hom := by
    rw [TrihomData.omegaSrcNatIso_hom, hTgt]
    exact (G.omega_naturality
      (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)).symm
  have hBoth := Bicategory.twoStepNaturality
    (omegaPrefixAssocNat F G u₁ u₂ u₃).hom
    (TrihomData.omegaSrcNatIso G.toTrihomData (F.map₂ u₁) (F.map₂ u₂) (F.map₂ u₃)).hom
    (omegaPrefixTgtNat F G u₁ u₂ u₃).hom
    a₀.hom a₁.hom ω₀.hom ω₁.hom hAssoc hOmega
  have hStage₀ :
      (omegaPrefixConvertStage F G f g h).hom =
        a₀.hom ≫ ω₀.hom := by
    simp only [omegaPrefixConvertStage, a₀, ω₀, Iso.trans_hom]
  have hStage₁ :
      (omegaPrefixConvertStage F G f' g' h').hom =
        a₁.hom ≫ ω₁.hom := by
    simp only [omegaPrefixConvertStage, a₁, ω₁, Iso.trans_hom]
  rw [hStage₀, hStage₁]
  exact hBoth

private def omegaMapGStage (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (omegaPrefixSrc F G f g h ≫
        G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))) ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) ≅
      omegaPrefixTgt F G f g h ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) :=
  Bicategory.twoFactorComparisonIso
    (omegaPrefixConvertStage F G f g h)
    (Iso.refl (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
      G.map₂ (F.chiApp f (g ≫ h))))

private lemma omegaMapGStage_naturality (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaAfterReassocNat F G u₁ u₂ u₃).hom ≫
        ((omegaMapGStage F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁ (omegaMapGStage F G f' g' h').hom) ≫
        (omegaTgtFactor F G u₁ u₂ u₃).hom := by
  have hTail :
      (omegaTailNat F G u₁ u₂ u₃).hom ≫
          ((Iso.refl (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
            G.map₂ (F.chiApp f (g ≫ h)))).hom ▷
              G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
        (G.map₂ (F.map₂ u₁ ⊗ₜ (F.map₂ u₂ ⊗ₜ F.map₂ u₃)) ◁
            (Iso.refl (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
              G.map₂ (F.chiApp f' (g' ≫ h')))).hom) ≫
          (omegaTailNat F G u₁ u₂ u₃).hom := by
    simp
  have h := Bicategory.twoFactorNaturalityIso_congr
    (omegaPrefixConvertStage F G f g h)
    (omegaPrefixConvertStage F G f' g' h')
    (Iso.refl (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
      G.map₂ (F.chiApp f (g ≫ h))))
    (Iso.refl (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
      G.map₂ (F.chiApp f' (g' ≫ h'))))
    (omegaPrefixAssocNat F G u₁ u₂ u₃)
    (omegaPrefixTgtNat F G u₁ u₂ u₃)
    (omegaTailNat F G u₁ u₂ u₃)
    (omegaTailNat F G u₁ u₂ u₃)
    (omegaPrefixConvertStage_naturality F G u₁ u₂ u₃) hTail
  simpa only [omegaAfterReassocNat, omegaTgtFactor, omegaMapGStage,
    omegaTailNat] using h

private lemma compOmegaMiddle_hom (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compOmegaMiddle F G f g h).hom =
      ((((omegaMapFStage F G f g h).hom ≫
        (omegaMapSplitStage F G f g h).hom) ≫
        (omegaReassocStage F G f g h).hom) ≫
        (omegaMapGStage F G f g h).hom) := by
  dsimp only [compOmegaMiddle, omegaMapFStage, omegaMapSplitStage,
    omegaTgtSplit, omegaReassocStage, omegaMapGStage,
    omegaPrefixConvertStage]
  simp only [Iso.trans_hom, Category.assoc]

/-- Middle naturality: factored source commutes with `compOmegaMiddle` via
mapped `F.omega` and `G.omega` naturalities. -/
private lemma omegaMiddle_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaSrcFactor F G u₁ u₂ u₃).hom ≫
        ((compOmegaMiddle F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      ((((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃))) ◁
          (compOmegaMiddle F G f' g' h').hom) ≫
        (omegaTgtFactor F G u₁ u₂ u₃).hom := by
  rw! [compOmegaMiddle_hom F G f g h, compOmegaMiddle_hom F G f' g' h']
  exact Bicategory.fourStepNaturality
    (nA := (omegaSrcFactor F G u₁ u₂ u₃).hom)
    (nB := (omegaAfterFNat F G u₁ u₂ u₃).hom)
    (nC := (omegaAfterSplitNat F G u₁ u₂ u₃).hom)
    (nD := (omegaAfterReassocNat F G u₁ u₂ u₃).hom)
    (nE := (omegaTgtFactor F G u₁ u₂ u₃).hom)
    (i₀ := (omegaMapFStage F G f g h).hom)
    (i₁ := (omegaMapFStage F G f' g' h').hom)
    (j₀ := (omegaMapSplitStage F G f g h).hom)
    (j₁ := (omegaMapSplitStage F G f' g' h').hom)
    (k₀ := (omegaReassocStage F G f g h).hom)
    (k₁ := (omegaReassocStage F G f' g' h').hom)
    (l₀ := (omegaMapGStage F G f g h).hom)
    (l₁ := (omegaMapGStage F G f' g' h').hom)
    (omegaMapFStage_naturality F G u₁ u₂ u₃)
    (omegaMapSplitStage_naturality F G u₁ u₂ u₃)
    (omegaReassocStage_naturality F G u₁ u₂ u₃)
    (omegaMapGStage_naturality F G u₁ u₂ u₃)

private def omegaCollapseStage8 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixTgt F G f g h ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) ≅
      α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h)) ≫
        ((G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)) ≫
          (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ≫
            (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
              G.map₂ (F.chiApp f (g ≫ h))))) := by
  let A := G.map₁ (F.map₁ f)
  let B := G.map₁ (F.map₁ g)
  let C := G.map₁ (F.map₁ h)
  let aABC := α_ₜ A B C
  let wL := A ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)
  let gA := G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h)
  let q₂ := G.map₂ (F.map₁ f ◁ₜ F.chiApp g h)
  let q₃ := G.map₂ (F.chiApp f (g ≫ h))
  exact (α_ aABC (wL ≫ gA) (q₂ ≫ q₃)) ≪≫
    whiskerLeftIso aABC (α_ wL gA (q₂ ≫ q₃))

private def omegaAfterCollapse8Nat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫
        (α_ₜ (G.map₁ (F.map₁ f')) (G.map₁ (F.map₁ g'))
            (G.map₁ (F.map₁ h')) ≫
          ((G.map₁ (F.map₁ f') ◁ₜ G.chiApp (F.map₁ g') (F.map₁ h')) ≫
            (G.chiApp (F.map₁ f') (F.map₁ g' ≫ F.map₁ h') ≫
              (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
                G.map₂ (F.chiApp f' (g' ≫ h')))))) ≅
      (α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g))
          (G.map₁ (F.map₁ h)) ≫
        ((G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)) ≫
          (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ≫
            (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
              G.map₂ (F.chiApp f (g ≫ h)))))) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by
  let nA := assocNat (G.map₂ (F.map₂ u₁))
    (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nB := squareTensorLeft (G.map₂ (F.map₂ u₁))
    (G.chiNat (F.map₂ u₂) (F.map₂ u₃))
  let nC := G.chiNat (F.map₂ u₁) (F.map₂ u₂ ⊗ₜ F.map₂ u₃)
  let nD := G.mapSquare (squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃))
  let nE := G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃))
  exact Bicategory.twoFactorNaturalityIso nA
    (Bicategory.twoFactorNaturalityIso nB
      (Bicategory.twoFactorNaturalityIso nC
        (Bicategory.twoFactorNaturalityIso nD nE)))

private lemma omegaCollapseStage8_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaTgtFactor F G u₁ u₂ u₃).hom ≫
        ((omegaCollapseStage8 F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaCollapseStage8 F G f' g' h').hom) ≫
        (omegaAfterCollapse8Nat F G u₁ u₂ u₃).hom := by
  let nA := assocNat (G.map₂ (F.map₂ u₁))
    (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nB := squareTensorLeft (G.map₂ (F.map₂ u₁))
    (G.chiNat (F.map₂ u₂) (F.map₂ u₃))
  let nC := G.chiNat (F.map₂ u₁) (F.map₂ u₂ ⊗ₜ F.map₂ u₃)
  let nD := G.mapSquare (squareTensorLeft (F.map₂ u₁) (F.chiNat u₂ u₃))
  let nE := G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃))
  let nBC := Bicategory.twoFactorNaturalityIso nB nC
  let nDE := Bicategory.twoFactorNaturalityIso nD nE
  let nSrc := Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso nA nBC) nDE
  let nMid := Bicategory.twoFactorNaturalityIso nA
    (Bicategory.twoFactorNaturalityIso nBC nDE)
  let nCDE := Bicategory.twoFactorNaturalityIso nC nDE
  let nFinal := Bicategory.twoFactorNaturalityIso nA
    (Bicategory.twoFactorNaturalityIso nB nCDE)
  let aABC₀ := α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g))
    (G.map₁ (F.map₁ h))
  let aABC₁ := α_ₜ (G.map₁ (F.map₁ f')) (G.map₁ (F.map₁ g'))
    (G.map₁ (F.map₁ h'))
  let wL₀ := G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)
  let wL₁ := G.map₁ (F.map₁ f') ◁ₜ G.chiApp (F.map₁ g') (F.map₁ h')
  let gA₀ := G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h)
  let gA₁ := G.chiApp (F.map₁ f') (F.map₁ g' ≫ F.map₁ h')
  let q₂₀ := G.map₂ (F.map₁ f ◁ₜ F.chiApp g h)
  let q₂₁ := G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h')
  let q₃₀ := G.map₂ (F.chiApp f (g ≫ h))
  let q₃₁ := G.map₂ (F.chiApp f' (g' ≫ h'))
  let tail₀ := q₂₀ ≫ q₃₀
  let tail₁ := q₂₁ ≫ q₃₁
  let outer₀ := α_ aABC₀ (wL₀ ≫ gA₀) tail₀
  let outer₁ := α_ aABC₁ (wL₁ ≫ gA₁) tail₁
  let innerAssoc₀ := α_ wL₀ gA₀ tail₀
  let innerAssoc₁ := α_ wL₁ gA₁ tail₁
  let inner₀ := Bicategory.twoFactorComparisonIso
    (Iso.refl aABC₀) innerAssoc₀
  let inner₁ := Bicategory.twoFactorComparisonIso
    (Iso.refl aABC₁) innerAssoc₁
  have hOuter := Bicategory.threeFactorReassocNaturality nA nBC nDE
  have hInnerCore := Bicategory.threeFactorReassocNaturality nB nC nDE
  have hInner := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl aABC₀) (Iso.refl aABC₁) innerAssoc₀ innerAssoc₁
    nA nA (Bicategory.twoFactorNaturalityIso nBC nDE)
    (Bicategory.twoFactorNaturalityIso nB nCDE) (by simp) hInnerCore
  have hBoth := Bicategory.twoStepNaturality
    (nA := nSrc.hom) (nB := nMid.hom) (nC := nFinal.hom)
    (i₀ := outer₀.hom) (i₁ := outer₁.hom)
    (j₀ := inner₀.hom) (j₁ := inner₁.hom) hOuter hInner
  have hSrcNat : omegaTgtFactor F G u₁ u₂ u₃ = nSrc := rfl
  have hFinalNat : omegaAfterCollapse8Nat F G u₁ u₂ u₃ = nFinal := rfl
  have hStage₀ : (omegaCollapseStage8 F G f g h).hom =
      outer₀.hom ≫ inner₀.hom := by
    simp only [omegaCollapseStage8, outer₀, inner₀, innerAssoc₀,
      aABC₀, wL₀, gA₀, tail₀, q₂₀, q₃₀,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
  have hStage₁ : (omegaCollapseStage8 F G f' g' h').hom =
      outer₁.hom ≫ inner₁.hom := by
    simp only [omegaCollapseStage8, outer₁, inner₁, innerAssoc₁,
      aABC₁, wL₁, gA₁, tail₁, q₂₁, q₃₁,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
  rw [hSrcNat, hFinalNat, hStage₀, hStage₁]
  exact hBoth

private def omegaCollapseStage9 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h)) ≫
        ((G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)) ≫
          (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ≫
            (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
              G.map₂ (F.chiApp f (g ≫ h))))) ≅
      α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h)) ≫
        ((G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)) ≫
          ((G.map₁ (F.map₁ f) ◁ₜ G.map₂ (F.chiApp g h)) ≫
            (G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
              G.map₂ (F.chiApp f (g ≫ h))))) := by
  let A := G.map₁ (F.map₁ f)
  let B := G.map₁ (F.map₁ g)
  let C := G.map₁ (F.map₁ h)
  let aABC := α_ₜ A B C
  let wL := A ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)
  let gA := G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h)
  let q₂ := G.map₂ (F.map₁ f ◁ₜ F.chiApp g h)
  let q₃ := G.map₂ (F.chiApp f (g ≫ h))
  let gF := G.chiApp (F.map₁ f) (F.map₁ (g ≫ h))
  let mF := G.map₂ (F.chiApp g h)
  exact whiskerLeftIso aABC
    (whiskerLeftIso wL
      ((α_ gA q₂ q₃).symm ≪≫
        whiskerRightIso
          (G.chiNatWhiskerLeft (F.map₁ f) (F.chiApp g h)).symm q₃ ≪≫
        α_ (A ◁ₜ mF) gF q₃))

private def omegaAfterCollapse9Nat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫
        (α_ₜ (G.map₁ (F.map₁ f')) (G.map₁ (F.map₁ g'))
            (G.map₁ (F.map₁ h')) ≫
          ((G.map₁ (F.map₁ f') ◁ₜ G.chiApp (F.map₁ g') (F.map₁ h')) ≫
            ((G.map₁ (F.map₁ f') ◁ₜ G.map₂ (F.chiApp g' h')) ≫
              (G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h')) ≫
                G.map₂ (F.chiApp f' (g' ≫ h')))))) ≅
      (α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g))
          (G.map₁ (F.map₁ h)) ≫
        ((G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)) ≫
          ((G.map₁ (F.map₁ f) ◁ₜ G.map₂ (F.chiApp g h)) ≫
            (G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
              G.map₂ (F.chiApp f (g ≫ h)))))) ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by
  let nA := assocNat (G.map₂ (F.map₂ u₁))
    (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nB := squareTensorLeft (G.map₂ (F.map₂ u₁))
    (G.chiNat (F.map₂ u₂) (F.map₂ u₃))
  let nL := squareTensorLeft (G.map₂ (F.map₂ u₁))
    (G.mapSquare (F.chiNat u₂ u₃))
  let nGF := G.chiNat (F.map₂ u₁) (F.map₂ (u₂ ⊗ₜ u₃))
  let nQ₃ := G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃))
  exact Bicategory.twoFactorNaturalityIso nA
    (Bicategory.twoFactorNaturalityIso nB
      (Bicategory.twoFactorNaturalityIso nL
        (Bicategory.twoFactorNaturalityIso nGF nQ₃)))

private lemma omegaCollapseChiSlide_naturality_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let m₀ := F.chiApp g h
    let m₁ := F.chiApp g' h'
    let q₀ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (v ≫ 𝟙 (F.map₁ f'), l ≫ m₁)
    let q₁ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (𝟙 (F.map₁ f) ≫ v, m₀ ≫ r)
    let β : q₀ ⟶ q₁ :=
      (((ρ_ v) ≪≫ (λ_ v).symm).hom, (F.chiNat u₂ u₃).hom)
    ((chiSrc G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)).map₂ β ▷
        G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h'))) ≫
        (G.chiNat q₁.1 q₁.2).hom =
      (G.chiNat q₀.1 q₀.2).hom ≫
        (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
          (chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)).map₂ β) := by
  dsimp only
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let r := F.map₂ (u₂ ⊗ₜ u₃)
  let m₀ := F.chiApp g h
  let m₁ := F.chiApp g' h'
  let q₀ :
      (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
        (F.map₁ f', F.map₁ (g' ≫ h')) :=
    (v ≫ 𝟙 (F.map₁ f'), l ≫ m₁)
  let q₁ :
      (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
        (F.map₁ f', F.map₁ (g' ≫ h')) :=
    (𝟙 (F.map₁ f) ≫ v, m₀ ≫ r)
  let β : q₀ ⟶ q₁ :=
    ((show
        (v ≫ 𝟙 (F.map₁ f')) ⟶ (𝟙 (F.map₁ f) ≫ v) from
      ((ρ_ v) ≪≫ (λ_ v).symm).hom), (F.chiNat u₂ u₃).hom)
  exact (G.chi (F.obj a) (F.obj b) (F.obj d)).hom.naturality_naturality
    (a := (F.map₁ f, F.map₁ g ≫ F.map₁ h))
    (b := (F.map₁ f', F.map₁ (g' ≫ h')))
    (f := q₀) (g := q₁) β

private lemma omegaCollapseChiSlide_chiSrc_map₂_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let m₀ := F.chiApp g h
    let m₁ := F.chiApp g' h'
    let q₀ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (v ≫ 𝟙 (F.map₁ f'), l ≫ m₁)
    let q₁ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (𝟙 (F.map₁ f) ≫ v, m₀ ≫ r)
    let β : q₀ ⟶ q₁ :=
      (((ρ_ v) ≪≫ (λ_ v).symm).hom, (F.chiNat u₂ u₃).hom)
    (chiSrc G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)).map₂ β =
      (TricategoryStruct.comp'
        (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
        (c := G.obj (F.obj d))).map₂
        ((G.homPf (F.obj a) (F.obj b)).map₂
            (((ρ_ v) ≪≫ (λ_ v).symm).hom),
          (G.homPf (F.obj b) (F.obj d)).map₂ (F.chiNat u₂ u₃).hom) := by
  dsimp only
  rfl

private lemma omegaCollapseChiSlide_chiTgt_map₂_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let m₀ := F.chiApp g h
    let m₁ := F.chiApp g' h'
    let q₀ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (v ≫ 𝟙 (F.map₁ f'), l ≫ m₁)
    let q₁ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (𝟙 (F.map₁ f) ≫ v, m₀ ≫ r)
    let β : q₀ ⟶ q₁ :=
      (((ρ_ v) ≪≫ (λ_ v).symm).hom, (F.chiNat u₂ u₃).hom)
    (chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)).map₂ β =
      (G.homPf (F.obj a) (F.obj d)).map₂
        ((TricategoryStruct.comp'
          (a := F.obj a) (b := F.obj b) (c := F.obj d)).map₂ β) := by
  dsimp only
  rfl

set_option backward.isDefEq.respectTransparency false in
private def omegaCollapseChiSlideSourceLeftCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let m₁ := F.chiApp g' h'
    (G.map₂ v ⊗ₜ G.map₂ l) ≫
        (G.map₁ (F.map₁ f') ◁ₜ G.map₂ m₁) ≅
      G.map₂ (v ≫ 𝟙 (F.map₁ f')) ⊗ₜ G.map₂ (l ≫ m₁) := by
  dsimp only
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let m₁ := F.chiApp g' h'
  let H₁ := G.homPf (F.obj a) (F.obj b)
  let H₂ := G.homPf (F.obj b) (F.obj d)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj d))
  let e₁ := H₁.mapComp v (𝟙 (F.map₁ f')) ≪≫
    whiskerLeftIso (H₁.map v) (H₁.mapId (F.map₁ f'))
  exact
    (mU.mapComp
      (a := (H₁.obj (F.map₁ f), H₂.obj (F.map₁ g ≫ F.map₁ h)))
      (b := (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ g' ≫ F.map₁ h')))
      (c := (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ (g' ≫ h'))))
      (H₁.map v, H₂.map l)
      (𝟙 (H₁.obj (F.map₁ f')), H₂.map m₁)).symm ≪≫
      (mU.map₂Iso (e₁.prod (H₂.mapComp l m₁))).symm

set_option backward.isDefEq.respectTransparency false in
private def omegaCollapseChiSlideSourceRightCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let m₀ := F.chiApp g h
    (G.map₁ (F.map₁ f) ◁ₜ G.map₂ m₀) ≫
        (G.map₂ v ⊗ₜ G.map₂ r) ≅
      G.map₂ (𝟙 (F.map₁ f) ≫ v) ⊗ₜ G.map₂ (m₀ ≫ r) := by
  dsimp only
  let v := F.map₂ u₁
  let r := F.map₂ (u₂ ⊗ₜ u₃)
  let m₀ := F.chiApp g h
  let H₁ := G.homPf (F.obj a) (F.obj b)
  let H₂ := G.homPf (F.obj b) (F.obj d)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj d))
  let e₁ := H₁.mapComp (𝟙 (F.map₁ f)) v ≪≫
    whiskerRightIso (H₁.mapId (F.map₁ f)) (H₁.map v)
  exact
    (mU.mapComp
      (a := (H₁.obj (F.map₁ f), H₂.obj (F.map₁ g ≫ F.map₁ h)))
      (b := (H₁.obj (F.map₁ f), H₂.obj (F.map₁ (g ≫ h))))
      (c := (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ (g' ≫ h'))))
      (𝟙 (H₁.obj (F.map₁ f)), H₂.map m₀)
      (H₁.map v, H₂.map r)).symm ≪≫
      (mU.map₂Iso (e₁.prod (H₂.mapComp m₀ r))).symm

set_option backward.isDefEq.respectTransparency false in
private def omegaCollapseChiSlideTargetLeftCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let m₁ := F.chiApp g' h'
    G.map₂ ((v ≫ 𝟙 (F.map₁ f')) ⊗ₜ (l ≫ m₁)) ≅
      G.map₂ (v ⊗ₜ l) ≫ G.map₂ (F.map₁ f' ◁ₜ m₁) := by
  dsimp only
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let m₁ := F.chiApp g' h'
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cL := mT.mapComp
    (a := (F.map₁ f, F.map₁ g ≫ F.map₁ h))
    (b := (F.map₁ f', F.map₁ g' ≫ F.map₁ h'))
    (c := (F.map₁ f', F.map₁ (g' ≫ h')))
    (v, l) (𝟙 (F.map₁ f'), m₁)
  exact H.map₂Iso cL ≪≫
    H.mapComp (v ⊗ₜ l) (F.map₁ f' ◁ₜ m₁)

set_option backward.isDefEq.respectTransparency false in
private def omegaCollapseChiSlideTargetRightCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let m₀ := F.chiApp g h
    G.map₂ ((𝟙 (F.map₁ f) ≫ v) ⊗ₜ (m₀ ≫ r)) ≅
      G.map₂ (F.map₁ f ◁ₜ m₀) ≫ G.map₂ (v ⊗ₜ r) := by
  dsimp only
  let v := F.map₂ u₁
  let r := F.map₂ (u₂ ⊗ₜ u₃)
  let m₀ := F.chiApp g h
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cR := mT.mapComp
    (a := (F.map₁ f, F.map₁ g ≫ F.map₁ h))
    (b := (F.map₁ f, F.map₁ (g ≫ h)))
    (c := (F.map₁ f', F.map₁ (g' ≫ h')))
    (𝟙 (F.map₁ f), m₀) (v, r)
  exact H.map₂Iso cR ≪≫
    H.mapComp (F.map₁ f ◁ₜ m₀) (v ⊗ₜ r)

set_option backward.isDefEq.respectTransparency false in
private lemma omegaCollapseChiSlide_source_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let m₀ := F.chiApp g h
    let m₁ := F.chiApp g' h'
    let q₀ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (v ≫ 𝟙 (F.map₁ f'), l ≫ m₁)
    let q₁ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (𝟙 (F.map₁ f) ≫ v, m₀ ≫ r)
    let β : q₀ ⟶ q₁ :=
      (((ρ_ v) ≪≫ (λ_ v).symm).hom, (F.chiNat u₂ u₃).hom)
    (squareTensorLeft
      (G.map₂ v) (G.mapSquare (F.chiNat u₂ u₃))).hom ≫
        (omegaCollapseChiSlideSourceRightCompare F G u₁ u₂ u₃).hom =
      (omegaCollapseChiSlideSourceLeftCompare F G u₁ u₂ u₃).hom ≫
        (chiSrc G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)).map₂ β := by
  dsimp only
  let H₁ := G.homPf (F.obj a) (F.obj b)
  let H₂ := G.homPf (F.obj b) (F.obj d)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj d))
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let r := F.map₂ (u₂ ⊗ₜ u₃)
  let m₀ := F.chiApp g h
  let m₁ := F.chiApp g' h'
  let s := F.chiNat u₂ u₃
  let t := (ρ_ v) ≪≫ (λ_ v).symm
  let eL₁ := H₁.mapComp v (𝟙 (F.map₁ f')) ≪≫
    whiskerLeftIso (H₁.map v) (H₁.mapId (F.map₁ f'))
  let eR₁ := H₁.mapComp (𝟙 (F.map₁ f)) v ≪≫
    whiskerRightIso (H₁.mapId (F.map₁ f)) (H₁.map v)
  let eL := eL₁.prod (H₂.mapComp l m₁)
  let eR := eR₁.prod (H₂.mapComp m₀ r)
  let βG :
      (H₁.map (v ≫ 𝟙 (F.map₁ f')), H₂.map (l ≫ m₁)) ⟶
        (H₁.map (𝟙 (F.map₁ f) ≫ v), H₂.map (m₀ ≫ r)) :=
    (H₁.map₂ t.hom, H₂.map₂ s.hom)
  let σ := ((ρ_ (H₁.map v)) ≪≫ (λ_ (H₁.map v)).symm).prod
    (H₂.mapSquare s)
  have hPair : σ.hom = eL.inv ≫ βG ≫ eR.hom := by
    apply Prod.ext
    · dsimp only [σ, eL, eR, βG, eL₁, eR₁, t]
      simp only [Iso.prod_hom, Iso.prod_inv, prod_comp,
        Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
        Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_hom,
        PrelaxFunctor.map₂_comp]
      rw [H₁.whiskerLeft_mapId_inv v]
      have hLeft := H₁.toLax.map₂_leftUnitor v
      change H₁.map₂ ((λ_ v).inv) =
        (λ_ (H₁.map v)).inv ≫
          ((H₁.mapId _).inv ▷ H₁.map v) ≫
          (H₁.mapComp (𝟙 _) v).inv at hLeft
      rw [hLeft]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id_assoc]
      rw [← H₁.map₂_comp_assoc (ρ_ v).inv (ρ_ v).hom]
      simp only [Iso.inv_hom_id, PrelaxFunctor.map₂_id,
        Category.id_comp, Bicategory.inv_hom_whiskerRight,
        Category.comp_id]
    · dsimp only [σ, eL, eR, βG, v, l, r, m₀, m₁]
      unfold Pseudofunctor.mapSquare
      simp only [Iso.prod_hom, Iso.prod_inv, prod_comp,
        Iso.trans_hom, Iso.symm_hom,
        Pseudofunctor.map₂Iso_hom']
  let X :
      (H₁.obj (F.map₁ f), H₂.obj (F.map₁ g ≫ F.map₁ h)) ⟶
        (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ (g' ≫ h'))) :=
    (H₁.map v ≫ 𝟙 (H₁.obj (F.map₁ f')),
      H₂.map l ≫ H₂.map m₁)
  let Y :
      (H₁.obj (F.map₁ f), H₂.obj (F.map₁ g ≫ F.map₁ h)) ⟶
        (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ (g' ≫ h'))) :=
    (𝟙 (H₁.obj (F.map₁ f)) ≫ H₁.map v,
      H₂.map m₀ ≫ H₂.map r)
  have hMapped := congrArg (fun z : X ⟶ Y => mU.map₂ z) hPair
  let cL := mU.mapComp
    (a := (H₁.obj (F.map₁ f), H₂.obj (F.map₁ g ≫ F.map₁ h)))
    (b := (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ g' ≫ F.map₁ h')))
    (c := (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ (g' ≫ h'))))
    (H₁.map v, H₂.map l)
    (𝟙 (H₁.obj (F.map₁ f')), H₂.map m₁)
  let cR := mU.mapComp
    (a := (H₁.obj (F.map₁ f), H₂.obj (F.map₁ g ≫ F.map₁ h)))
    (b := (H₁.obj (F.map₁ f), H₂.obj (F.map₁ (g ≫ h))))
    (c := (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ (g' ≫ h'))))
    (𝟙 (H₁.obj (F.map₁ f)), H₂.map m₀)
    (H₁.map v, H₂.map r)
  let R :
      (H₁.obj (F.map₁ f), H₂.obj (F.map₁ g ≫ F.map₁ h)) ⟶
        (H₁.obj (F.map₁ f'), H₂.obj (F.map₁ (g' ≫ h'))) :=
    (H₁.map (𝟙 (F.map₁ f) ≫ v), H₂.map (m₀ ≫ r))
  have hER := congrArg (fun z : R ⟶ R => mU.map₂ z) eR.hom_inv_id
  rw [mU.map₂_comp] at hER
  rw [mU.map₂_id R] at hER
  have hCtx := congrArg
    (fun z => cL.inv ≫ z ≫ mU.map₂ eR.inv) hMapped
  rw [mU.map₂_comp] at hCtx
  rw [mU.map₂_comp] at hCtx
  simp only [Category.assoc] at hCtx
  rw [hER] at hCtx
  rw [omegaCollapseChiSlide_chiSrc_map₂_raw F G u₁ u₂ u₃]
  dsimp only [omegaCollapseChiSlideSourceLeftCompare,
    omegaCollapseChiSlideSourceRightCompare,
    TricategoryStruct.squareTensorLeft, TrihomData.mapSquare]
  simp only [Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂_comp,
    Category.assoc, _root_.id]
  rw [Iso.hom_inv_id_assoc]
  simpa only [H₁, H₂, mU, v, l, r, m₀, m₁, s, t, eL₁, eR₁,
    eL, eR, βG, σ, X, Y, cL, cR, R, Pseudofunctor.mapSquare,
    map₂Iso_inv', Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂_comp, Category.assoc, Category.comp_id] using hCtx

set_option backward.isDefEq.respectTransparency false in
private lemma omegaCollapseChiSlide_target_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let m₀ := F.chiApp g h
    let m₁ := F.chiApp g' h'
    let q₀ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (v ≫ 𝟙 (F.map₁ f'), l ≫ m₁)
    let q₁ :
        (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
          (F.map₁ f', F.map₁ (g' ≫ h')) :=
      (𝟙 (F.map₁ f) ≫ v, m₀ ≫ r)
    let β : q₀ ⟶ q₁ :=
      (((ρ_ v) ≪≫ (λ_ v).symm).hom, (F.chiNat u₂ u₃).hom)
    (omegaCollapseChiSlideTargetLeftCompare F G u₁ u₂ u₃).hom ≫
        (G.mapSquare
          (squareTensorLeft v (F.chiNat u₂ u₃))).hom =
      (chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)).map₂ β ≫
        (omegaCollapseChiSlideTargetRightCompare F G u₁ u₂ u₃).hom := by
  dsimp only
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let m₁ := F.chiApp g' h'
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cL := mT.mapComp
    (a := (F.map₁ f, F.map₁ g ≫ F.map₁ h))
    (b := (F.map₁ f', F.map₁ g' ≫ F.map₁ h'))
    (c := (F.map₁ f', F.map₁ (g' ≫ h')))
    (v, l) (𝟙 (F.map₁ f'), m₁)
  rw [omegaCollapseChiSlide_chiTgt_map₂_raw F G u₁ u₂ u₃]
  dsimp only [omegaCollapseChiSlideTargetLeftCompare,
    omegaCollapseChiSlideTargetRightCompare,
    TricategoryStruct.squareTensorLeft, TrihomData.mapSquare]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.prod_hom, prod_Hom,
    Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂_comp,
    Category.assoc, Iso.hom_inv_id_assoc, _root_.id]
  rw [← H.map₂_comp_assoc cL.hom cL.inv]
  simp only [Iso.hom_inv_id, PrelaxFunctor.map₂_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma omegaCollapseChiSlide_q₀_comp
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let m₁ := F.chiApp g' h'
    let s := F.chiNat u₂ u₃
    let rs := squareTensorLeft v s
    let j₁ := G.chiNatWhiskerLeft (F.map₁ f') m₁
    let nSrc := Bicategory.twoFactorNaturalityIso
      (G.chiNat v l) (G.mapSquare rs)
    ((omegaCollapseChiSlideSourceLeftCompare F G u₁ u₂ u₃).hom ▷
        G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h'))) ≫
        (G.chiNat (v ≫ 𝟙 (F.map₁ f')) (l ≫ m₁)).hom ≫
        (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
          ((omegaCollapseChiSlideTargetLeftCompare F G u₁ u₂ u₃).hom ≫
            (G.mapSquare rs).hom)) =
      (α_ _ _ _).hom ≫
        (((G.map₂ v ⊗ₜ G.map₂ l) ◁ j₁.hom) ≫ nSrc.hom) ≫
        (α_ _ _ _).hom := by
  dsimp only
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let m₁ := F.chiApp g' h'
  let x :
      (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
        (F.map₁ f', F.map₁ g' ≫ F.map₁ h') :=
    (v, l)
  let y :
      (F.map₁ f', F.map₁ g' ≫ F.map₁ h') ⟶
        (F.map₁ f', F.map₁ (g' ≫ h')) :=
    (𝟙 (F.map₁ f'), m₁)
  have hComp :=
    (G.chi (F.obj a) (F.obj b) (F.obj d)).hom.naturality_comp x y
  dsimp only [x, y] at hComp
  let s := F.chiNat u₂ u₃
  let rs := squareTensorLeft v s
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cL := mT.mapComp
    (a := (F.map₁ f, F.map₁ g ≫ F.map₁ h))
    (b := (F.map₁ f', F.map₁ g' ≫ F.map₁ h'))
    (c := (F.map₁ f', F.map₁ (g' ≫ h')))
    (v, l) (𝟙 (F.map₁ f'), m₁)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj d))
  let eId :
      (𝟙 (G.map₁ (F.map₁ f')), G.map₂ m₁) ≅
        (G.map₂ (𝟙 (F.map₁ f')), G.map₂ m₁) :=
    (G.mapId₂ (F.map₁ f')).symm.prod (Iso.refl (G.map₂ m₁))
  let fU :
      (G.map₁ (F.map₁ f), G.map₁ (F.map₁ g ≫ F.map₁ h)) ⟶
        (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ g' ≫ F.map₁ h')) :=
    (G.map₂ v, G.map₂ l)
  let gU :
      (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ g' ≫ F.map₁ h')) ⟶
        (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ (g' ≫ h'))) :=
    (𝟙 (G.map₁ (F.map₁ f')), G.map₂ m₁)
  let hU :
      (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ g' ≫ F.map₁ h')) ⟶
        (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ (g' ≫ h'))) :=
    (G.map₂ (𝟙 (F.map₁ f')), G.map₂ m₁)
  let k :
      (G.map₁ (F.map₁ f') ◁ₜ G.map₂ m₁) ≅
        (G.map₂ (𝟙 (F.map₁ f')) ⊗ₜ G.map₂ m₁) :=
    mU.map₂Iso eId
  have hSource :
      (omegaCollapseChiSlideSourceLeftCompare F G u₁ u₂ u₃).hom ≫
          ((chiSrc G.obj G.homPf
            (F.obj a) (F.obj b) (F.obj d)).mapComp x y).hom =
        (G.map₂ v ⊗ₜ G.map₂ l) ◁ k.hom := by
    dsimp only [omegaCollapseChiSlideSourceLeftCompare,
      eId, fU, gU, hU, k, v, l, m₁, x, y]
    simp only [Pseudofunctor.comp_mapComp_hom_component,
      Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, prod_comp, prod_Hom,
      Pseudofunctor.map₂Iso_hom', map₂Iso_inv',
      Bicategory.whiskerLeftIso_inv, Category.assoc, _root_.id]
    slice_lhs 2 3 =>
      change mU.map₂ _ ≫ mU.map₂ _
      rw [← mU.map₂_comp]
    simp only [prod_comp, prod_Hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    let zU : fU ≫ gU ⟶ fU ≫ hU :=
      (G.map₂ v ◁ (G.mapId₂ (F.map₁ f')).inv,
        𝟙 (G.map₂ l ≫ G.map₂ m₁))
    have hzU : zU = fU ◁ eId.hom := by
      apply Prod.ext
      · rfl
      · change 𝟙 (G.map₂ l ≫ G.map₂ m₁) =
          G.map₂ l ◁ 𝟙 (G.map₂ m₁)
        exact (Bicategory.whiskerLeft_id _ _).symm
    change
      (mU.mapComp fU gU).inv ≫ mU.map₂ zU ≫
          (mU.mapComp fU hU).hom =
        mU.map fU ◁ mU.map₂ eId.hom
    rw [hzU, mU.map₂_whisker_left]
    simp only [Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.whiskerLeft_comp] at hComp
  change
    (G.chiNat (v ≫ 𝟙 (F.map₁ f')) (l ≫ m₁)).hom ≫
        (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
          H.map₂ cL.hom) ≫
        (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
          (H.mapComp (v ⊗ₜ l) (F.map₁ f' ◁ₜ m₁)).hom) = _ at hComp
  let tail := G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
    (G.mapSquare rs).hom
  have hCompTail := congrArg (fun z => z ≫ tail) hComp
  simp only [Category.assoc] at hCompTail
  simp only [Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.prodMap_map] at hCompTail
  dsimp only [omegaCollapseChiSlideSourceLeftCompare,
    omegaCollapseChiSlideTargetLeftCompare,
    TrihomData.chiNatWhiskerLeft]
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Pseudofunctor.map₂Iso_hom',
    Category.assoc, _root_.id]
  rw [hCompTail]
  let appC := G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h'))
  have hSourceApp := congrArg (fun z => z ▷ appC) hSource
  simp only [Bicategory.comp_whiskerRight] at hSourceApp
  dsimp only [omegaCollapseChiSlideSourceLeftCompare] at hSourceApp
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
    Iso.trans_hom, Iso.symm_hom, _root_.id] at hSourceApp
  rw [← Category.assoc, hSourceApp]
  bicat_normalize

set_option backward.isDefEq.respectTransparency false in
private lemma omegaCollapseChiSlide_q₁_comp
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let m₀ := F.chiApp g h
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let s := F.chiNat u₂ u₃
    let nLead := squareTensorLeft (G.map₂ v) (G.mapSquare s)
    let nTgt := Bicategory.twoFactorNaturalityIso nLead (G.chiNat v r)
    let j₀ := G.chiNatWhiskerLeft (F.map₁ f) m₀
    (((nLead.hom ≫
      (omegaCollapseChiSlideSourceRightCompare F G u₁ u₂ u₃).hom) ▷
        G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h'))) ≫
        (G.chiNat (𝟙 (F.map₁ f) ≫ v) (m₀ ≫ r)).hom ≫
        (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
          (omegaCollapseChiSlideTargetRightCompare F G u₁ u₂ u₃).hom)) =
      (α_ _ _ _).hom ≫
        (nTgt.hom ≫
          (whiskerRightIso j₀ (G.map₂ (v ⊗ₜ r))).hom) ≫
        (α_ _ _ _).hom := by
  dsimp only
  let v := F.map₂ u₁
  let m₀ := F.chiApp g h
  let r := F.map₂ (u₂ ⊗ₜ u₃)
  let x :
      (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
        (F.map₁ f, F.map₁ (g ≫ h)) :=
    (𝟙 (F.map₁ f), m₀)
  let y :
      (F.map₁ f, F.map₁ (g ≫ h)) ⟶
        (F.map₁ f', F.map₁ (g' ≫ h')) :=
    (v, r)
  have hComp :=
    (G.chi (F.obj a) (F.obj b) (F.obj d)).hom.naturality_comp x y
  dsimp only [x, y] at hComp
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj d)
  let H := G.homPf (F.obj a) (F.obj d)
  let cR := mT.mapComp
    (a := (F.map₁ f, F.map₁ g ≫ F.map₁ h))
    (b := (F.map₁ f, F.map₁ (g ≫ h)))
    (c := (F.map₁ f', F.map₁ (g' ≫ h')))
    (𝟙 (F.map₁ f), m₀) (v, r)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj d))
  let eId :
      (𝟙 (G.map₁ (F.map₁ f)), G.map₂ m₀) ≅
        (G.map₂ (𝟙 (F.map₁ f)), G.map₂ m₀) :=
    (G.mapId₂ (F.map₁ f)).symm.prod (Iso.refl (G.map₂ m₀))
  let fU :
      (G.map₁ (F.map₁ f), G.map₁ (F.map₁ g ≫ F.map₁ h)) ⟶
        (G.map₁ (F.map₁ f), G.map₁ (F.map₁ (g ≫ h))) :=
    (𝟙 (G.map₁ (F.map₁ f)), G.map₂ m₀)
  let hU :
      (G.map₁ (F.map₁ f), G.map₁ (F.map₁ g ≫ F.map₁ h)) ⟶
        (G.map₁ (F.map₁ f), G.map₁ (F.map₁ (g ≫ h))) :=
    (G.map₂ (𝟙 (F.map₁ f)), G.map₂ m₀)
  let gU :
      (G.map₁ (F.map₁ f), G.map₁ (F.map₁ (g ≫ h))) ⟶
        (G.map₁ (F.map₁ f'), G.map₁ (F.map₁ (g' ≫ h'))) :=
    (G.map₂ v, G.map₂ r)
  have hSource :
      (omegaCollapseChiSlideSourceRightCompare F G u₁ u₂ u₃).hom ≫
          ((chiSrc G.obj G.homPf
            (F.obj a) (F.obj b) (F.obj d)).mapComp x y).hom =
        mU.map₂ eId.hom ▷ mU.map gU := by
    dsimp only [omegaCollapseChiSlideSourceRightCompare,
      eId, fU, hU, gU, v, m₀, r, x, y]
    simp only [Pseudofunctor.comp_mapComp_hom_component,
      Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, prod_comp, prod_Hom,
      map₂Iso_inv',
      Bicategory.whiskerRightIso_inv, Category.assoc, _root_.id]
    slice_lhs 2 3 =>
      change mU.map₂ _ ≫ mU.map₂ _
      rw [← mU.map₂_comp]
    simp only [prod_comp, prod_Hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    let zU : fU ≫ gU ⟶ hU ≫ gU :=
      ((G.mapId₂ (F.map₁ f)).inv ▷ G.map₂ v,
        𝟙 (G.map₂ m₀ ≫ G.map₂ r))
    have hzU : zU = eId.hom ▷ gU := by
      apply Prod.ext
      · rfl
      · change 𝟙 (G.map₂ m₀ ≫ G.map₂ r) =
          𝟙 (G.map₂ m₀) ▷ G.map₂ r
        exact (Bicategory.id_whiskerRight _ _).symm
    change
      (mU.mapComp fU gU).inv ≫ mU.map₂ zU ≫
          (mU.mapComp hU gU).hom =
        mU.map₂ eId.hom ▷ mU.map gU
    rw [hzU, mU.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.whiskerLeft_comp] at hComp
  change
    (G.chiNat (𝟙 (F.map₁ f) ≫ v) (m₀ ≫ r)).hom ≫
        (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
          H.map₂ cR.hom) ≫
        (G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h) ◁
          (H.mapComp (F.map₁ f ◁ₜ m₀) (v ⊗ₜ r)).hom) = _ at hComp
  let s := F.chiNat u₂ u₃
  let nLead := squareTensorLeft (G.map₂ v) (G.mapSquare s)
  let appC := G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h'))
  let head := ((nLead.hom ≫
    (omegaCollapseChiSlideSourceRightCompare F G u₁ u₂ u₃).hom) ▷ appC)
  have hCompHead := congrArg (fun z => head ≫ z) hComp
  simp only [Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.prodMap_map] at hCompHead
  dsimp only [head, nLead, s, appC, H, cR, mT, v, m₀, r] at hCompHead
  dsimp only [omegaCollapseChiSlideSourceRightCompare,
    omegaCollapseChiSlideTargetRightCompare,
    TrihomData.chiNatWhiskerLeft] at hCompHead ⊢
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Pseudofunctor.map₂Iso_hom',
    Category.assoc, _root_.id] at hCompHead ⊢
  rw [hCompHead]
  have hSourceApp := congrArg (fun z => z ▷ appC) hSource
  simp only [Bicategory.comp_whiskerRight] at hSourceApp
  dsimp only [omegaCollapseChiSlideSourceRightCompare] at hSourceApp
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
    Iso.trans_hom, Iso.symm_hom, _root_.id] at hSourceApp
  bicat_rewrite using hSourceApp normalizing
    [Pseudofunctor.comp_mapComp_hom_component,
      Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
      Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.map₂Iso_hom', Bicategory.comp_whiskerRight,
      Category.assoc, _root_.id]
  let src := omegaCollapseChiSlideSourceRightCompare F G u₁ u₂ u₃
  let M : mU.map fU ≫ mU.map gU ⟶ mU.map hU ≫ mU.map gU :=
    mU.map₂ eId.hom ▷ mU.map gU
  let srcW := whiskerRightIso src appC
  have hShell :
      (((nLead.hom ≫ src.hom) ▷ appC) ≫ ((src.inv ≫ M) ▷ appC)) =
        ((nLead.hom ≫ M) ▷ appC) := by
    simp only [Bicategory.comp_whiskerRight, Category.assoc]
    change
      (nLead.hom ▷ appC) ≫ srcW.hom ≫ srcW.inv ≫ (M ▷ appC) =
        (nLead.hom ▷ appC) ≫ (M ▷ appC)
    simp only [Iso.hom_inv_id_assoc]
  dsimp only [src, omegaCollapseChiSlideSourceRightCompare] at hShell
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Pseudofunctor.map₂Iso_hom', map₂Iso_inv',
    Bicategory.comp_whiskerRight, Category.assoc, _root_.id] at hShell
  bicat_rewrite using hShell normalizing
    [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Pseudofunctor.map₂Iso_hom', map₂Iso_inv',
      Bicategory.comp_whiskerRight, Category.assoc, _root_.id]
  bicategory
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.comp_whiskerRight,
    Category.assoc]
  bicategory
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.comp_whiskerRight,
    Category.assoc]
  simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp]
  let κ : mU.map fU ⟶ mU.map hU := mU.map₂ eId.hom
  let ν := (G.chiNat v r).hom
  have hEx := (Bicategory.whisker_exchange κ ν).symm
  bicat_rewrite using hEx
  bicategory

private lemma omegaCollapseChiSlide_middle
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let v := F.map₂ u₁
    let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
    let m₀ := F.chiApp g h
    let m₁ := F.chiApp g' h'
    let r := F.map₂ (u₂ ⊗ₜ u₃)
    let s := F.chiNat u₂ u₃
    let rs := squareTensorLeft v s
    let nLead := squareTensorLeft (G.map₂ v) (G.mapSquare s)
    let nTgt := Bicategory.twoFactorNaturalityIso nLead (G.chiNat v r)
    let nSrc := Bicategory.twoFactorNaturalityIso
      (G.chiNat v l) (G.mapSquare rs)
    let j₀ := G.chiNatWhiskerLeft (F.map₁ f) m₀
    let j₁ := G.chiNatWhiskerLeft (F.map₁ f') m₁
    (α_ _ _ _).hom ≫
        (nTgt.hom ≫
          (whiskerRightIso j₀ (G.map₂ (v ⊗ₜ r))).hom) ≫
        (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫
        (((G.map₂ v ⊗ₜ G.map₂ l) ◁ j₁.hom) ≫ nSrc.hom) ≫
        (α_ _ _ _).hom := by
  dsimp only
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let m₀ := F.chiApp g h
  let m₁ := F.chiApp g' h'
  let r := F.map₂ (u₂ ⊗ₜ u₃)
  let s := F.chiNat u₂ u₃
  let rs := squareTensorLeft v s
  let q₀ :
      (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
        (F.map₁ f', F.map₁ (g' ≫ h')) :=
    (v ≫ 𝟙 (F.map₁ f'), l ≫ m₁)
  let q₁ :
      (F.map₁ f, F.map₁ g ≫ F.map₁ h) ⟶
        (F.map₁ f', F.map₁ (g' ≫ h')) :=
    (𝟙 (F.map₁ f) ≫ v, m₀ ≫ r)
  let β : q₀ ⟶ q₁ :=
    ((show
        (v ≫ 𝟙 (F.map₁ f')) ⟶ (𝟙 (F.map₁ f) ≫ v) from
      ((ρ_ v) ≪≫ (λ_ v).symm).hom), s.hom)
  let χS := chiSrc G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)
  let χT := chiTgt G.obj G.homPf (F.obj a) (F.obj b) (F.obj d)
  let appA := G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h)
  let appC := G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h'))
  let SL := omegaCollapseChiSlideSourceLeftCompare F G u₁ u₂ u₃
  let SR := omegaCollapseChiSlideSourceRightCompare F G u₁ u₂ u₃
  let TL := omegaCollapseChiSlideTargetLeftCompare F G u₁ u₂ u₃
  let TR := omegaCollapseChiSlideTargetRightCompare F G u₁ u₂ u₃
  let nLead := squareTensorLeft (G.map₂ v) (G.mapSquare s)
  let nTgt := Bicategory.twoFactorNaturalityIso nLead (G.chiNat v r)
  let nSrc := Bicategory.twoFactorNaturalityIso
    (G.chiNat v l) (G.mapSquare rs)
  let n₀ := G.chiNat q₀.1 q₀.2
  let n₁ := G.chiNat q₁.1 q₁.2
  let j₀ := G.chiNatWhiskerLeft (F.map₁ f) m₀
  let j₁ := G.chiNatWhiskerLeft (F.map₁ f') m₁
  have hSrc : nLead.hom ≫ SR.hom = SL.hom ≫ χS.map₂ β := by
    simpa only [v, l, m₀, m₁, r, s, q₀, q₁, β,
      χS, SL, SR, nLead] using
      omegaCollapseChiSlide_source_face F G u₁ u₂ u₃
  have hNat :
      (χS.map₂ β ▷ appC) ≫ n₁.hom =
        n₀.hom ≫ (appA ◁ χT.map₂ β) := by
    simpa only [v, l, m₀, m₁, r, s, q₀, q₁, β,
      χS, χT, appA, appC, n₀, n₁] using
      omegaCollapseChiSlide_naturality_naturality F G u₁ u₂ u₃
  have hTgt :
      TL.hom ≫ (G.mapSquare rs).hom = χT.map₂ β ≫ TR.hom := by
    simpa only [v, l, m₀, m₁, r, s, rs, q₀, q₁, β,
      χT, TL, TR] using
      omegaCollapseChiSlide_target_face F G u₁ u₂ u₃
  have hSrcCtx := congrArg
    (fun z => (z ▷ appC) ≫ n₁.hom ≫ (appA ◁ TR.hom)) hSrc
  have hNatCtx := congrArg
    (fun z => (SL.hom ▷ appC) ≫ z ≫ (appA ◁ TR.hom)) hNat
  have hTgtCtx := congrArg
    (fun z => (SL.hom ▷ appC) ≫ n₀.hom ≫ (appA ◁ z)) hTgt.symm
  have hCore :
      ((nLead.hom ≫ SR.hom) ▷ appC) ≫ n₁.hom ≫
          (appA ◁ TR.hom) =
        (SL.hom ▷ appC) ≫ n₀.hom ≫
          (appA ◁ (TL.hom ≫ (G.mapSquare rs).hom)) := by
    calc
      _ = ((SL.hom ≫ χS.map₂ β) ▷ appC) ≫ n₁.hom ≫
          (appA ◁ TR.hom) := by exact hSrcCtx
      _ = (SL.hom ▷ appC) ≫
          ((χS.map₂ β ▷ appC) ≫ n₁.hom) ≫
          (appA ◁ TR.hom) := by bicategory
      _ = (SL.hom ▷ appC) ≫
          (n₀.hom ≫ (appA ◁ χT.map₂ β)) ≫
          (appA ◁ TR.hom) := by exact hNatCtx
      _ = (SL.hom ▷ appC) ≫ n₀.hom ≫
          (appA ◁ (χT.map₂ β ≫ TR.hom)) := by bicategory
      _ = _ := by exact hTgtCtx
  have hQ₀ :
      (SL.hom ▷ appC) ≫ n₀.hom ≫
          (appA ◁ (TL.hom ≫ (G.mapSquare rs).hom)) =
        (α_ _ _ _).hom ≫
          (((G.map₂ v ⊗ₜ G.map₂ l) ◁ j₁.hom) ≫ nSrc.hom) ≫
          (α_ _ _ _).hom := by
    simpa only [v, l, m₁, s, rs, q₀, appA, appC,
      SL, TL, n₀, nSrc, j₁] using
      omegaCollapseChiSlide_q₀_comp F G u₁ u₂ u₃
  have hQ₁ :
      ((nLead.hom ≫ SR.hom) ▷ appC) ≫ n₁.hom ≫
          (appA ◁ TR.hom) =
        (α_ _ _ _).hom ≫
          (nTgt.hom ≫
            (whiskerRightIso j₀ (G.map₂ (v ⊗ₜ r))).hom) ≫
          (α_ _ _ _).hom := by
    simpa only [v, m₀, r, s, q₁, appA, appC, SR, TR,
      nLead, nTgt, n₁, j₀] using
      omegaCollapseChiSlide_q₁_comp F G u₁ u₂ u₃
  exact hQ₁.symm.trans (hCore.trans hQ₀)

private lemma omegaCollapseStage9_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaAfterCollapse8Nat F G u₁ u₂ u₃).hom ≫
        ((omegaCollapseStage9 F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaCollapseStage9 F G f' g' h').hom) ≫
        (omegaAfterCollapse9Nat F G u₁ u₂ u₃).hom := by
  let v := F.map₂ u₁
  let l := F.map₂ u₂ ⊗ₜ F.map₂ u₃
  let r := F.map₂ (u₂ ⊗ₜ u₃)
  let s := F.chiNat u₂ u₃
  let rs := squareTensorLeft v s
  let nA := assocNat (G.map₂ v)
    (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nB := squareTensorLeft (G.map₂ v)
    (G.chiNat (F.map₂ u₂) (F.map₂ u₃))
  let nGA := G.chiNat v l
  let nQ₂ := G.mapSquare rs
  let nL := squareTensorLeft (G.map₂ v) (G.mapSquare s)
  let nGF := G.chiNat v r
  let nQ₃ := G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃))
  let nSrcCore := Bicategory.twoFactorNaturalityIso nGA nQ₂
  let nTgtCore := Bicategory.twoFactorNaturalityIso nL nGF
  let nBefore := Bicategory.twoFactorNaturalityIso nGA
    (Bicategory.twoFactorNaturalityIso nQ₂ nQ₃)
  let nAssoc := Bicategory.twoFactorNaturalityIso nSrcCore nQ₃
  let nSlide := Bicategory.twoFactorNaturalityIso nTgtCore nQ₃
  let nAfter := Bicategory.twoFactorNaturalityIso nL
    (Bicategory.twoFactorNaturalityIso nGF nQ₃)
  let p₀ := α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g))
    (G.map₁ (F.map₁ h))
  let p₁ := α_ₜ (G.map₁ (F.map₁ f')) (G.map₁ (F.map₁ g'))
    (G.map₁ (F.map₁ h'))
  let w₀ := G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)
  let w₁ := G.map₁ (F.map₁ f') ◁ₜ G.chiApp (F.map₁ g') (F.map₁ h')
  let m₀ := F.chiApp g h
  let m₁ := F.chiApp g' h'
  let gA₀ := G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h)
  let gA₁ := G.chiApp (F.map₁ f') (F.map₁ g' ≫ F.map₁ h')
  let q₂₀ := G.map₂ (F.map₁ f ◁ₜ m₀)
  let q₂₁ := G.map₂ (F.map₁ f' ◁ₜ m₁)
  let q₃₀ := G.map₂ (F.chiApp f (g ≫ h))
  let q₃₁ := G.map₂ (F.chiApp f' (g' ≫ h'))
  let mL₀ := G.map₁ (F.map₁ f) ◁ₜ G.map₂ m₀
  let mL₁ := G.map₁ (F.map₁ f') ◁ₜ G.map₂ m₁
  let gF₀ := G.chiApp (F.map₁ f) (F.map₁ (g ≫ h))
  let gF₁ := G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h'))
  let j₀ := G.chiNatWhiskerLeft (F.map₁ f) m₀
  let j₁ := G.chiNatWhiskerLeft (F.map₁ f') m₁
  have hShell := omegaCollapseChiSlide_middle F G u₁ u₂ u₃
  dsimp only at hShell
  have hForward :
      nTgtCore.hom ≫ (j₀.hom ▷ G.map₂ (v ⊗ₜ r)) =
        ((G.map₂ v ⊗ₜ G.map₂ l) ◁ j₁.hom) ≫ nSrcCore.hom := by
    simp only [Bicategory.whiskerRightIso_hom] at hShell
    bicat_normalize using hShell
  have hInverse := Bicategory.isoNaturalityInv nTgtCore.hom nSrcCore.hom j₀ j₁ hForward
  have hTail :
      nQ₃.hom ≫ ((Iso.refl q₃₀).hom ▷
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (G.map₂ (F.map₂ u₁ ⊗ₜ F.map₂ (u₂ ⊗ₜ u₃)) ◁
        (Iso.refl q₃₁).hom) ≫ nQ₃.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nQ₃.hom
  let jLift₀ := Bicategory.twoFactorComparisonIso j₀.symm (Iso.refl q₃₀)
  let jLift₁ := Bicategory.twoFactorComparisonIso j₁.symm (Iso.refl q₃₁)
  have hSlide := Bicategory.twoFactorNaturalityIso_congr
    j₀.symm j₁.symm (Iso.refl q₃₀) (Iso.refl q₃₁)
    nSrcCore nTgtCore nQ₃ nQ₃ hInverse hTail
  let r₀ := (α_ gA₀ q₂₀ q₃₀).symm
  let r₁ := (α_ gA₁ q₂₁ q₃₁).symm
  let a₀ := α_ mL₀ gF₀ q₃₀
  let a₁ := α_ mL₁ gF₁ q₃₁
  have hR := Bicategory.twoFactorNaturalityIso_assoc nGA nQ₂ nQ₃
  have hA := Bicategory.threeFactorReassocNaturality nL nGF nQ₃
  have hCore := Bicategory.threeStepNaturality
    (nA := nBefore.hom) (nB := nAssoc.hom)
    (nC := nSlide.hom) (nD := nAfter.hom)
    (i₀ := r₀.hom) (i₁ := r₁.hom)
    (j₀ := jLift₀.hom) (j₁ := jLift₁.hom)
    (k₀ := a₀.hom) (k₁ := a₁.hom) hR hSlide hA
  have hJ₀ : jLift₀.hom = (whiskerRightIso j₀.symm q₃₀).hom := by
    simp only [jLift₀, Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id]
  have hJ₁ : jLift₁.hom = (whiskerRightIso j₁.symm q₃₁).hom := by
    simp only [jLift₁, Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id]
  let s₀ := r₀ ≪≫ (whiskerRightIso j₀.symm q₃₀ ≪≫ a₀)
  let s₁ := r₁ ≪≫ (whiskerRightIso j₁.symm q₃₁ ≪≫ a₁)
  have hCoreStage :
      nBefore.hom ≫ (s₀.hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
        ((G.map₂ v ⊗ₜ G.map₂ l) ◁
          s₁.hom) ≫ nAfter.hom := by
    simpa only [s₀, s₁, Iso.trans_hom, hJ₀, hJ₁,
      Category.assoc] using hCore
  let wStage₀ := Bicategory.twoFactorComparisonIso (Iso.refl w₀) s₀
  let wStage₁ := Bicategory.twoFactorComparisonIso (Iso.refl w₁) s₁
  have hWLead :
      nB.hom ≫ ((Iso.refl w₀).hom ▷
        (G.map₂ v ⊗ₜ G.map₂ l)) =
      ((G.map₂ v ⊗ₜ (G.map₂ (F.map₂ u₂) ⊗ₜ G.map₂ (F.map₂ u₃))) ◁
        (Iso.refl w₁).hom) ≫ nB.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nB.hom
  have hW := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl w₀) (Iso.refl w₁) s₀ s₁
    nB nB nBefore nAfter hWLead hCoreStage
  let pStage₀ := Bicategory.twoFactorComparisonIso (Iso.refl p₀) wStage₀
  let pStage₁ := Bicategory.twoFactorComparisonIso (Iso.refl p₁) wStage₁
  have hPLead :
      nA.hom ≫ ((Iso.refl p₀).hom ▷
        (G.map₂ v ⊗ₜ (G.map₂ (F.map₂ u₂) ⊗ₜ G.map₂ (F.map₂ u₃)))) =
      (((G.map₂ v ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ◁
        (Iso.refl p₁).hom) ≫ nA.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nA.hom
  have hP := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl p₀) (Iso.refl p₁) wStage₀ wStage₁
    nA nA (Bicategory.twoFactorNaturalityIso nB nBefore)
    (Bicategory.twoFactorNaturalityIso nB nAfter) hPLead hW
  have hSrcNat : omegaAfterCollapse8Nat F G u₁ u₂ u₃ =
      Bicategory.twoFactorNaturalityIso nA
        (Bicategory.twoFactorNaturalityIso nB nBefore) := rfl
  have hTgtNat : omegaAfterCollapse9Nat F G u₁ u₂ u₃ =
      Bicategory.twoFactorNaturalityIso nA
        (Bicategory.twoFactorNaturalityIso nB nAfter) := rfl
  let wRaw₀ := whiskerLeftIso w₀ s₀
  let wRaw₁ := whiskerLeftIso w₁ s₁
  let pRaw₀ := whiskerLeftIso p₀ wRaw₀
  let pRaw₁ := whiskerLeftIso p₁ wRaw₁
  have hWStage₀ : wStage₀.hom = wRaw₀.hom := by
    simp only [wStage₀, wRaw₀,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
  have hWStage₁ : wStage₁.hom = wRaw₁.hom := by
    simp only [wStage₁, wRaw₁,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
  have hPStage₀ : pStage₀.hom = pRaw₀.hom := by
    simp only [pStage₀, pRaw₀,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp, hWStage₀]
  have hPStage₁ : pStage₁.hom = pRaw₁.hom := by
    simp only [pStage₁, pRaw₁,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp, hWStage₁]
  have hActual₀ : (omegaCollapseStage9 F G f g h).hom = pRaw₀.hom := by
    dsimp only [omegaCollapseStage9, pRaw₀, wRaw₀, s₀,
      p₀, w₀, gA₀, q₂₀, q₃₀, mL₀, gF₀, j₀, r₀, a₀]
  have hActual₁ : (omegaCollapseStage9 F G f' g' h').hom = pRaw₁.hom := by
    dsimp only [omegaCollapseStage9, pRaw₁, wRaw₁, s₁,
      p₁, w₁, gA₁, q₂₁, q₃₁, mL₁, gF₁, j₁, r₁, a₁]
  have hStage₀ : (omegaCollapseStage9 F G f g h).hom = pStage₀.hom :=
    hActual₀.trans hPStage₀.symm
  have hStage₁ : (omegaCollapseStage9 F G f' g' h').hom = pStage₁.hom :=
    hActual₁.trans hPStage₁.symm
  rw [hSrcNat, hTgtNat, hStage₀, hStage₁]
  exact hP

private def omegaCompTgtExpanded (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
      G.map₁ (F.map₁ (f ≫ (g ≫ h))) :=
  α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h)) ≫
    ((G.map₁ (F.map₁ f) ◁ₜ
        (G.chiApp (F.map₁ g) (F.map₁ h) ≫ G.map₂ (F.chiApp g h))) ≫
      (G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
        G.map₂ (F.chiApp f (g ≫ h))))

private def omegaCompTgtExpandedNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaCompTgtExpanded F G f' g' h' ≅
      omegaCompTgtExpanded F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) :=
  Bicategory.twoFactorNaturalityIso
    (assocNat (G.map₂ (F.map₂ u₁))
      (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃)))
    (Bicategory.twoFactorNaturalityIso
      (squareTensorLeft (G.map₂ (F.map₂ u₁))
        (Bicategory.twoFactorNaturalityIso
          (G.chiNat (F.map₂ u₂) (F.map₂ u₃))
          (G.mapSquare (F.chiNat u₂ u₃))))
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (F.map₂ u₁) (F.map₂ (u₂ ⊗ₜ u₃)))
        (G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃)))))

private lemma compOmegaTgt_eq_expanded (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h =
      omegaCompTgtExpanded F G f g h := by
  simp only [TrihomData.omegaTgt, omegaCompTgtExpanded,
    TrihomData.comp_chiApp, TrihomData.comp_map₁]
  rfl

private def omegaCompTgtExpandedNatTransported
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
        K.omegaTgt f' g' h' ≅
      K.omegaTgt f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := omegaCompTgtExpandedNat F G u₁ u₂ u₃
  let Y := ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
      G.map₂ (F.map₂ u₃)) ≫ omegaCompTgtExpanded F G f' g' h'
  let Y' := ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
    K.omegaTgt f' g' h'
  let Z := omegaCompTgtExpanded F G f g h ≫
    G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
  let Z' := K.omegaTgt f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))
  have hY : Y = Y' := by
    dsimp only [Y, Y', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaTgt_eq_expanded F G f' g' h']
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaTgt_eq_expanded F G f g h]
    rfl
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  exact cast hType n

private lemma omegaCompTgtExpandedNatTransported_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    HEq (omegaCompTgtExpandedNatTransported F G u₁ u₂ u₃)
      (omegaCompTgtExpandedNat F G u₁ u₂ u₃) := by
  unfold omegaCompTgtExpandedNatTransported
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := omegaCompTgtExpandedNat F G u₁ u₂ u₃
  let Y := ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
      G.map₂ (F.map₂ u₃)) ≫ omegaCompTgtExpanded F G f' g' h'
  let Y' := ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
    K.omegaTgt f' g' h'
  let Z := omegaCompTgtExpanded F G f g h ≫
    G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
  let Z' := K.omegaTgt f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))
  have hY : Y = Y' := by
    dsimp only [Y, Y', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaTgt_eq_expanded F G f' g' h']
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z', K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaTgt_eq_expanded F G f g h]
    rfl
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  change HEq (cast hType n) n
  exact cast_heq _ _

private lemma omegaCompTgtExpandedNatTransported_hom_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    HEq (omegaCompTgtExpandedNatTransported F G u₁ u₂ u₃).hom
      (omegaCompTgtExpandedNat F G u₁ u₂ u₃).hom := by
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  have hY :
      ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫ K.omegaTgt f' g' h' =
        ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ≫ omegaCompTgtExpanded F G f' g' h' := by
    dsimp only [K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaTgt_eq_expanded F G f' g' h']
    rfl
  have hZ :
      K.omegaTgt f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) =
        omegaCompTgtExpanded F G f g h ≫
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by
    dsimp only [K]
    simp only [TrihomData.comp_map₂]
    rw [compOmegaTgt_eq_expanded F G f g h]
    rfl
  exact CategoryTheory.heq_iso_hom hY hZ
    (omegaCompTgtExpandedNatTransported_heq F G u₁ u₂ u₃)

private lemma compOmegaTgtNatIso_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    HEq (TrihomData.omegaTgtNatIso K u₁ u₂ u₃)
      (omegaCompTgtExpandedNatTransported F G u₁ u₂ u₃) := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let isoK := TrihomData.omegaTgtNatIso K u₁ u₂ u₃
  let rawχ₂₃ := Bicategory.twoFactorNaturalityIso
    (G.chiNat (F.map₂ u₂) (F.map₂ u₃))
    (G.mapSquare (F.chiNat u₂ u₃))
  let rawχ₁ := Bicategory.twoFactorNaturalityIso
    (G.chiNat (F.map₂ u₁) (F.map₂ (u₂ ⊗ₜ u₃)))
    (G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃)))
  have hχ₂₃ : HEq (K.chiNat u₂ u₃) rawχ₂₃ :=
    (heq_of_eq (TrihomData.comp_chiNat
      F.toTrihomData G.toTrihomData u₂ u₃)).trans
      (compChiNatPasting_heq F.toTrihomData G.toTrihomData u₂ u₃)
  have hχ₁ : HEq (K.chiNat u₁ (u₂ ⊗ₜ u₃)) rawχ₁ :=
    (heq_of_eq (TrihomData.comp_chiNat
      F.toTrihomData G.toTrihomData u₁ (u₂ ⊗ₜ u₃))).trans
      (compChiNatPasting_heq F.toTrihomData G.toTrihomData
        u₁ (u₂ ⊗ₜ u₃))
  let leadK := assocNat (K.map₂ u₁) (K.map₂ u₂) (K.map₂ u₃)
  let leadRaw := assocNat (G.map₂ (F.map₂ u₁))
    (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  have hLead : HEq leadK leadRaw := by
    dsimp only [leadK, leadRaw, K, TrihomData.comp_map₂]
    exact HEq.rfl
  let midK := squareTensorLeft (K.map₂ u₁) (K.chiNat u₂ u₃)
  let midRaw := squareTensorLeft (G.map₂ (F.map₂ u₁)) rawχ₂₃
  have hq : K.chiApp g' h' =
      G.chiApp (F.map₁ g') (F.map₁ h') ≫ G.map₂ (F.chiApp g' h') := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData g' h'
  have hp : K.chiApp g h =
      G.chiApp (F.map₁ g) (F.map₁ h) ≫ G.map₂ (F.chiApp g h) := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData g h
  have hMid : HEq midK midRaw := by
    dsimp only [midK, midRaw, K, TrihomData.comp_map₁, TrihomData.comp_map₂]
    exact TricategoryStruct.squareTensorLeft_heq'
      (G.map₂ (F.map₂ u₁))
      (q := K.chiApp g' h')
      (Q := G.chiApp (F.map₁ g') (F.map₁ h') ≫ G.map₂ (F.chiApp g' h'))
      (p' := K.chiApp g h)
      (P' := G.chiApp (F.map₁ g) (F.map₁ h) ≫ G.map₂ (F.chiApp g h))
      hq hp (K.chiNat u₂ u₃) rawχ₂₃ hχ₂₃
  let tailK := Bicategory.twoFactorNaturalityIso midK
    (K.chiNat u₁ (u₂ ⊗ₜ u₃))
  let tailRaw := Bicategory.twoFactorNaturalityIso midRaw rawχ₁
  have hTailX :
      K.map₂ u₁ ⊗ₜ (K.map₂ u₂ ⊗ₜ K.map₂ u₃) =
        G.map₂ (F.map₂ u₁) ⊗ₜ
          (G.map₂ (F.map₂ u₂) ⊗ₜ G.map₂ (F.map₂ u₃)) := by rfl
  have hTailA' :
      K.map₁ f' ◁ₜ K.chiApp g' h' =
        G.map₁ (F.map₁ f') ◁ₜ
          (G.chiApp (F.map₁ g') (F.map₁ h') ≫ G.map₂ (F.chiApp g' h')) := by
    dsimp only [K, TrihomData.comp_map₁]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData g' h']
    rfl
  have hTailA :
      K.map₁ f ◁ₜ K.chiApp g h =
        G.map₁ (F.map₁ f) ◁ₜ
          (G.chiApp (F.map₁ g) (F.map₁ h) ≫ G.map₂ (F.chiApp g h)) := by
    dsimp only [K, TrihomData.comp_map₁]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData g h]
    rfl
  have hTailY :
      K.map₂ u₁ ⊗ₜ K.map₂ (u₂ ⊗ₜ u₃) =
        G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ (u₂ ⊗ₜ u₃)) := by rfl
  have hTailB' :
      K.chiApp f' (g' ≫ h') =
        G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h')) ≫
          G.map₂ (F.chiApp f' (g' ≫ h')) := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData f' (g' ≫ h')
  have hTailB :
      K.chiApp f (g ≫ h) =
        G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
          G.map₂ (F.chiApp f (g ≫ h)) := by
    simpa only [K] using TrihomData.comp_chiApp
      F.toTrihomData G.toTrihomData f (g ≫ h)
  have hTailZ : K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) =
      G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by rfl
  have hTail : HEq tailK tailRaw := by
    exact Bicategory.twoFactorNaturalityIso_heq hTailX hTailA' hTailA hTailY
      hTailB' hTailB hTailZ hMid hχ₁
  have hOuterX :
      (K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃ =
        (G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃) := by rfl
  have hOuterA' :
      α_ₜ (K.map₁ f') (K.map₁ g') (K.map₁ h') =
        α_ₜ (G.map₁ (F.map₁ f')) (G.map₁ (F.map₁ g'))
          (G.map₁ (F.map₁ h')) := by rfl
  have hOuterA :
      α_ₜ (K.map₁ f) (K.map₁ g) (K.map₁ h) =
        α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g))
          (G.map₁ (F.map₁ h)) := by rfl
  have hOuterY :
      K.map₂ u₁ ⊗ₜ (K.map₂ u₂ ⊗ₜ K.map₂ u₃) =
        G.map₂ (F.map₂ u₁) ⊗ₜ
          (G.map₂ (F.map₂ u₂) ⊗ₜ G.map₂ (F.map₂ u₃)) := by rfl
  have hOuterB' :
      (K.map₁ f' ◁ₜ K.chiApp g' h') ≫ K.chiApp f' (g' ≫ h') =
        (G.map₁ (F.map₁ f') ◁ₜ
          (G.chiApp (F.map₁ g') (F.map₁ h') ≫ G.map₂ (F.chiApp g' h'))) ≫
          (G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h')) ≫
            G.map₂ (F.chiApp f' (g' ≫ h'))) := by
    dsimp only [K, TrihomData.comp_map₁]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData g' h']
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f' (g' ≫ h')]
    rfl
  have hOuterB :
      (K.map₁ f ◁ₜ K.chiApp g h) ≫ K.chiApp f (g ≫ h) =
        (G.map₁ (F.map₁ f) ◁ₜ
          (G.chiApp (F.map₁ g) (F.map₁ h) ≫ G.map₂ (F.chiApp g h))) ≫
          (G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
            G.map₂ (F.chiApp f (g ≫ h))) := by
    dsimp only [K, TrihomData.comp_map₁]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData g h]
    rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f (g ≫ h)]
    rfl
  have hOuterZ : K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) =
      G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) := by rfl
  have hOuter : HEq
      (Bicategory.twoFactorNaturalityIso leadK tailK)
      (Bicategory.twoFactorNaturalityIso leadRaw tailRaw) := by
    exact Bicategory.twoFactorNaturalityIso_heq hOuterX hOuterA' hOuterA hOuterY
      hOuterB' hOuterB hOuterZ hLead hTail
  have hIsoRaw : HEq isoK (omegaCompTgtExpandedNat F G u₁ u₂ u₃) := by
    change HEq
      (Bicategory.twoFactorNaturalityIso leadK tailK)
      (Bicategory.twoFactorNaturalityIso leadRaw tailRaw)
    exact hOuter
  exact hIsoRaw.trans
    (omegaCompTgtExpandedNatTransported_heq F G u₁ u₂ u₃).symm

private lemma compOmegaTgtNat_eq_transported
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.omegaTgtNat u₁ u₂ u₃ =
      (omegaCompTgtExpandedNatTransported F G u₁ u₂ u₃).hom := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let isoK := TrihomData.omegaTgtNatIso K u₁ u₂ u₃
  have hData : isoK.hom = K.omegaTgtNat u₁ u₂ u₃ := by
    simpa only [isoK] using TrihomData.omegaTgtNatIso_hom K u₁ u₂ u₃
  have hIso := compOmegaTgtNatIso_heq F G u₁ u₂ u₃
  have hIsoHom :
      HEq isoK.hom (omegaCompTgtExpandedNatTransported F G u₁ u₂ u₃).hom :=
    CategoryTheory.heq_iso_hom rfl rfl hIso
  exact eq_of_heq ((heq_of_eq hData.symm).trans hIsoHom)

private def omegaCollapseStage10 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h)) ≫
        ((G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)) ≫
          ((G.map₁ (F.map₁ f) ◁ₜ G.map₂ (F.chiApp g h)) ≫
            (G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
              G.map₂ (F.chiApp f (g ≫ h))))) ≅
      omegaCompTgtExpanded F G f g h := by
  let A := G.map₁ (F.map₁ f)
  let B := G.map₁ (F.map₁ g)
  let C := G.map₁ (F.map₁ h)
  let aABC := α_ₜ A B C
  let g23 := G.chiApp (F.map₁ g) (F.map₁ h)
  let m23 := G.map₂ (F.chiApp g h)
  let wL := A ◁ₜ g23
  let mL := A ◁ₜ m23
  let tail := G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
    G.map₂ (F.chiApp f (g ≫ h))
  exact whiskerLeftIso aABC
    ((α_ wL mL tail).symm ≪≫
      Bicategory.twoFactorComparisonIso
        (whiskerLeftComp A g23 m23).symm (Iso.refl tail))

private lemma omegaCollapseStage10_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaAfterCollapse9Nat F G u₁ u₂ u₃).hom ≫
        ((omegaCollapseStage10 F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaCollapseStage10 F G f' g' h').hom) ≫
        (omegaCompTgtExpandedNat F G u₁ u₂ u₃).hom := by
  let x := G.map₂ (F.map₂ u₁)
  let nA := assocNat x (G.map₂ (F.map₂ u₂)) (G.map₂ (F.map₂ u₃))
  let nχ := G.chiNat (F.map₂ u₂) (F.map₂ u₃)
  let nF := G.mapSquare (F.chiNat u₂ u₃)
  let nB := squareTensorLeft x nχ
  let nL := squareTensorLeft x nF
  let nGF := G.chiNat (F.map₂ u₁) (F.map₂ (u₂ ⊗ₜ u₃))
  let nQ₃ := G.mapSquare (F.chiNat u₁ (u₂ ⊗ₜ u₃))
  let nTail := Bicategory.twoFactorNaturalityIso nGF nQ₃
  let nSplit := Bicategory.twoFactorNaturalityIso nB nL
  let nJoin := squareTensorLeft x
    (Bicategory.twoFactorNaturalityIso nχ nF)
  let nInnerSrc := Bicategory.twoFactorNaturalityIso nB
    (Bicategory.twoFactorNaturalityIso nL nTail)
  let nInnerMid := Bicategory.twoFactorNaturalityIso nSplit nTail
  let nInnerTgt := Bicategory.twoFactorNaturalityIso nJoin nTail
  let A₀ := G.map₁ (F.map₁ f)
  let A₁ := G.map₁ (F.map₁ f')
  let aABC₀ := α_ₜ A₀ (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h))
  let aABC₁ := α_ₜ A₁ (G.map₁ (F.map₁ g')) (G.map₁ (F.map₁ h'))
  let g23₀ := G.chiApp (F.map₁ g) (F.map₁ h)
  let g23₁ := G.chiApp (F.map₁ g') (F.map₁ h')
  let m23₀ := G.map₂ (F.chiApp g h)
  let m23₁ := G.map₂ (F.chiApp g' h')
  let wL₀ := A₀ ◁ₜ g23₀
  let wL₁ := A₁ ◁ₜ g23₁
  let mL₀ := A₀ ◁ₜ m23₀
  let mL₁ := A₁ ◁ₜ m23₁
  let tail₀ := G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
    G.map₂ (F.chiApp f (g ≫ h))
  let tail₁ := G.chiApp (F.map₁ f') (F.map₁ (g' ≫ h')) ≫
    G.map₂ (F.chiApp f' (g' ≫ h'))
  let c₀ := whiskerLeftComp A₀ g23₀ m23₀
  let c₁ := whiskerLeftComp A₁ g23₁ m23₁
  let r₀ := (α_ wL₀ mL₀ tail₀).symm
  let r₁ := (α_ wL₁ mL₁ tail₁).symm
  let j₀ := Bicategory.twoFactorComparisonIso c₀.symm (Iso.refl tail₀)
  let j₁ := Bicategory.twoFactorComparisonIso c₁.symm (Iso.refl tail₁)
  have hR := Bicategory.twoFactorNaturalityIso_assoc nB nL nTail
  have hC := TricategoryStruct.whiskerLeftComp_twoFactorNaturality x nχ nF
  have hCInv := Bicategory.isoNaturalityInv nJoin.hom nSplit.hom c₀ c₁ hC
  have hTail :
      nTail.hom ≫ ((Iso.refl tail₀).hom ▷
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ (u₂ ⊗ₜ u₃))) ◁
        (Iso.refl tail₁).hom) ≫ nTail.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nTail.hom
  have hJ := Bicategory.twoFactorNaturalityIso_congr
    c₀.symm c₁.symm (Iso.refl tail₀) (Iso.refl tail₁)
    nSplit nJoin nTail nTail hCInv hTail
  have hInner := Bicategory.twoStepNaturality
    (nA := nInnerSrc.hom) (nB := nInnerMid.hom) (nC := nInnerTgt.hom)
    (i₀ := r₀.hom) (i₁ := r₁.hom)
    (j₀ := j₀.hom) (j₁ := j₁.hom) hR hJ
  let s₀ := r₀ ≪≫ j₀
  let s₁ := r₁ ≪≫ j₁
  have hInnerStage :
      nInnerSrc.hom ≫ (s₀.hom ▷
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      ((x ⊗ₜ (G.map₂ (F.map₂ u₂) ⊗ₜ G.map₂ (F.map₂ u₃))) ◁
        s₁.hom) ≫ nInnerTgt.hom := by
    simpa only [s₀, s₁, Iso.trans_hom] using hInner
  let pStage₀ := Bicategory.twoFactorComparisonIso (Iso.refl aABC₀) s₀
  let pStage₁ := Bicategory.twoFactorComparisonIso (Iso.refl aABC₁) s₁
  have hOuter :
      nA.hom ≫ ((Iso.refl aABC₀).hom ▷
        (x ⊗ₜ (G.map₂ (F.map₂ u₂) ⊗ₜ G.map₂ (F.map₂ u₃)))) =
      (((x ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ G.map₂ (F.map₂ u₃)) ◁
        (Iso.refl aABC₁).hom) ≫ nA.hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact Category.comp_id nA.hom
  have hP := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl aABC₀) (Iso.refl aABC₁) s₀ s₁
    nA nA nInnerSrc nInnerTgt hOuter hInnerStage
  have hSrcNat : omegaAfterCollapse9Nat F G u₁ u₂ u₃ =
      Bicategory.twoFactorNaturalityIso nA nInnerSrc := rfl
  have hTgtNat : omegaCompTgtExpandedNat F G u₁ u₂ u₃ =
      Bicategory.twoFactorNaturalityIso nA nInnerTgt := rfl
  let pRaw₀ := whiskerLeftIso aABC₀ s₀
  let pRaw₁ := whiskerLeftIso aABC₁ s₁
  have hPStage₀ : pStage₀.hom = pRaw₀.hom := by
    simp only [pStage₀, pRaw₀,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
  have hPStage₁ : pStage₁.hom = pRaw₁.hom := by
    simp only [pStage₁, pRaw₁,
      Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.id_whiskerRight, Category.id_comp]
  have hActual₀ : (omegaCollapseStage10 F G f g h).hom = pRaw₀.hom := by
    dsimp only [omegaCollapseStage10, pRaw₀, s₀,
      aABC₀, A₀, g23₀, m23₀, wL₀, mL₀, tail₀, c₀, r₀, j₀]
  have hActual₁ : (omegaCollapseStage10 F G f' g' h').hom = pRaw₁.hom := by
    dsimp only [omegaCollapseStage10, pRaw₁, s₁,
      aABC₁, A₁, g23₁, m23₁, wL₁, mL₁, tail₁, c₁, r₁, j₁]
  have hStage₀ : (omegaCollapseStage10 F G f g h).hom = pStage₀.hom :=
    hActual₀.trans hPStage₀.symm
  have hStage₁ : (omegaCollapseStage10 F G f' g' h').hom = pStage₁.hom :=
    hActual₁.trans hPStage₁.symm
  rw [hSrcNat, hTgtNat, hStage₀, hStage₁]
  exact hP

private def omegaCollapseRaw (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixTgt F G f g h ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) ≅
      omegaCompTgtExpanded F G f g h :=
  omegaCollapseStage8 F G f g h ≪≫
    omegaCollapseStage9 F G f g h ≪≫
    omegaCollapseStage10 F G f g h

private lemma omegaCollapseRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (omegaTgtFactor F G u₁ u₂ u₃).hom ≫
        ((omegaCollapseRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) =
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
          G.map₂ (F.map₂ u₃)) ◁
          (omegaCollapseRaw F G f' g' h').hom) ≫
        (omegaCompTgtExpandedNat F G u₁ u₂ u₃).hom := by
  have h := Bicategory.threeStepNaturality
    (nA := (omegaTgtFactor F G u₁ u₂ u₃).hom)
    (nB := (omegaAfterCollapse8Nat F G u₁ u₂ u₃).hom)
    (nC := (omegaAfterCollapse9Nat F G u₁ u₂ u₃).hom)
    (nD := (omegaCompTgtExpandedNat F G u₁ u₂ u₃).hom)
    (i₀ := (omegaCollapseStage8 F G f g h).hom)
    (i₁ := (omegaCollapseStage8 F G f' g' h').hom)
    (j₀ := (omegaCollapseStage9 F G f g h).hom)
    (j₁ := (omegaCollapseStage9 F G f' g' h').hom)
    (k₀ := (omegaCollapseStage10 F G f g h).hom)
    (k₁ := (omegaCollapseStage10 F G f' g' h').hom)
    (omegaCollapseStage8_naturality F G u₁ u₂ u₃)
    (omegaCollapseStage9_naturality F G u₁ u₂ u₃)
    (omegaCollapseStage10_naturality F G u₁ u₂ u₃)
  simpa only [omegaCollapseRaw, Iso.trans_hom, Category.assoc] using h

private lemma compOmegaCollapse_heq_raw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (compOmegaCollapse F G f g h) (omegaCollapseRaw F G f g h) := by
  unfold compOmegaCollapse
  let n := omegaCollapseRaw F G f g h
  let Y := omegaPrefixTgt F G f g h ≫
    (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
      G.map₂ (F.chiApp f (g ≫ h)))
  let Z := omegaCompTgtExpanded F G f g h
  let Z' := (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h
  have hZ : Z = Z' := (compOmegaTgt_eq_expanded F G f g h).symm
  have hType : (Y ≅ Z) = (Y ≅ Z') := by
    rw [hZ]
  change HEq (cast hType n) n
  exact cast_heq _ _

private lemma compOmegaCollapse_hom_heq_raw (F : TrihomCells S T)
    (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    HEq (compOmegaCollapse F G f g h).hom
      (omegaCollapseRaw F G f g h).hom := by
  exact CategoryTheory.heq_iso_hom rfl
    (compOmegaTgt_eq_expanded F G f g h)
    (compOmegaCollapse_heq_raw F G f g h)

set_option backward.isDefEq.respectTransparency false in
private lemma omegaCollapseRaw_naturality_transported
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (omegaTgtFactor F G u₁ u₂ u₃).hom ≫
        ((compOmegaCollapse F G f g h).hom ▷
          K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) =
      (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
          (compOmegaCollapse F G f' g' h').hom) ≫
        (omegaCompTgtExpandedNatTransported F G u₁ u₂ u₃).hom := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  have hRaw := omegaCollapseRaw_naturality F G u₁ u₂ u₃
  have hStage₀ := compOmegaCollapse_hom_heq_raw F G f g h
  have hStage₁ := compOmegaCollapse_hom_heq_raw F G f' g' h'
  have hNat := omegaCompTgtExpandedNatTransported_hom_heq F G u₁ u₂ u₃
  have hMap : HEq (K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
      (G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) := by
    dsimp only [K, TrihomData.comp_map₂]
    exact HEq.rfl
  have hTriple : HEq ((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃)
      ((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) := by
    dsimp only [K, TrihomData.comp_map₂]
    exact HEq.rfl
  have hTgt₀ : K.omegaTgt f g h = omegaCompTgtExpanded F G f g h :=
    compOmegaTgt_eq_expanded F G f g h
  have hTgt₁ : K.omegaTgt f' g' h' = omegaCompTgtExpanded F G f' g' h' :=
    compOmegaTgt_eq_expanded F G f' g' h'
  let P := omegaPrefixTgt F G f g h ≫
    (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫ G.map₂ (F.chiApp f (g ≫ h)))
  let P' := omegaPrefixTgt F G f' g' h' ≫
    (G.map₂ (F.map₁ f' ◁ₜ F.chiApp g' h') ≫
      G.map₂ (F.chiApp f' (g' ≫ h')))
  have hBefore : HEq
      (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫ P')
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ P') :=
    heq_of_eq (congrArg (fun z => z ≫ P') (eq_of_heq hTriple))
  have hFactored : HEq
      (P ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
      (P ≫ G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) :=
    heq_of_eq (congrArg (fun z => P ≫ z) (eq_of_heq hMap))
  have hNatSrc : HEq
      (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ≫
        K.omegaTgt f' g' h')
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ≫ omegaCompTgtExpanded F G f' g' h') :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hTriple) hTgt₁)
  have hNatTgt : HEq
      (K.omegaTgt f g h ≫ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
      (omegaCompTgtExpanded F G f g h ≫
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) :=
    heq_of_eq (congrArg₂ (· ≫ ·) hTgt₀ (eq_of_heq hMap))
  have hStageRight : HEq
      ((compOmegaCollapse F G f g h).hom ▷
        K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))
      ((omegaCollapseRaw F G f g h).hom ▷
        G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)))) := by
    apply Bicategory.whiskerRightCell_heq rfl rfl rfl
    · exact HEq.rfl
    · exact heq_of_eq hTgt₀
    · exact hStage₀
    · exact hMap
  have hStageLeft : HEq
      (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
        (compOmegaCollapse F G f' g' h').hom)
      (((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ◁
        (omegaCollapseRaw F G f' g' h').hom) := by
    apply Bicategory.whiskerLeftCell_heq rfl rfl rfl
    · exact hTriple
    · exact HEq.rfl
    · exact heq_of_eq hTgt₁
    · exact hStage₁
  have hLeft : HEq
      ((omegaTgtFactor F G u₁ u₂ u₃).hom ≫
        ((compOmegaCollapse F G f g h).hom ▷
          K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))))
      ((omegaTgtFactor F G u₁ u₂ u₃).hom ≫
        ((omegaCollapseRaw F G f g h).hom ▷
          G.map₂ (F.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))))) := by
    exact CategoryTheory.heq_comp rfl (eq_of_heq hFactored) (eq_of_heq hNatTgt)
      HEq.rfl hStageRight
  have hRight : HEq
      ((((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
        (compOmegaCollapse F G f' g' h').hom) ≫
        (omegaCompTgtExpandedNatTransported F G u₁ u₂ u₃).hom)
      ((((G.map₂ (F.map₂ u₁) ⊗ₜ G.map₂ (F.map₂ u₂)) ⊗ₜ
        G.map₂ (F.map₂ u₃)) ◁
        (omegaCollapseRaw F G f' g' h').hom) ≫
        (omegaCompTgtExpandedNat F G u₁ u₂ u₃).hom) := by
    exact CategoryTheory.heq_comp (eq_of_heq hBefore) (eq_of_heq hNatSrc)
      (eq_of_heq hNatTgt) hStageLeft hNat
  apply eq_of_heq
  exact hLeft.trans ((heq_of_eq hRaw).trans hRight.symm)

set_option backward.isDefEq.respectTransparency false in
/-- Collapse naturality: factored target commutes with `compOmegaCollapse`. -/
private lemma omegaCollapse_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (omegaTgtFactor F G u₁ u₂ u₃).hom ≫
        ((compOmegaCollapse F G f g h).hom ▷ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃))) =
      ((((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃)) ◁
          (compOmegaCollapse F G f' g' h').hom) ≫
        K.omegaTgtNat u₁ u₂ u₃ := by
  dsimp only
  rw [compOmegaTgtNat_eq_transported F G u₁ u₂ u₃]
  exact omegaCollapseRaw_naturality_transported F G u₁ u₂ u₃

/-- `compOmega` is the composite of the three shared stages. -/
private lemma compOmega_hom (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (compOmega F G f g h).hom =
      ((compOmegaExpand F G f g h).hom ≫ (compOmegaMiddle F G f g h).hom) ≫
        (compOmegaCollapse F G f g h).hom := by
  change (compOmega F G f g h).hom =
    ((compOmegaExpand F G f g h ≪≫ compOmegaMiddle F G f g h) ≪≫
      compOmegaCollapse F G f g h).hom
  dsimp only [compOmega]
  exact (Category.assoc (compOmegaExpand F G f g h).hom
    (compOmegaMiddle F G f g h).hom (compOmegaCollapse F G f g h).hom).symm

/-- Naturality of the composite associativity modification `ω^{G∘F}`.

Together with `compOmega` this is the full modification datum: for every
triple `(u₁, u₂, u₃)` the square relating `K.omegaSrcNat` and `K.omegaTgtNat`
through `compOmega` commutes, where `K = TrihomData.comp F G`. -/
public theorem compOmega_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
        (compOmega F G f' g' h').hom) ≫ K.omegaTgtNat u₁ u₂ u₃ =
      K.omegaSrcNat u₁ u₂ u₃ ≫
        (compOmega F G f g h).hom ▷ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) := by
  dsimp only
  symm
  rw! [compOmega_hom F G f g h, compOmega_hom F G f' g' h']
  exact Bicategory.threeStepNaturality
    (nA := (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrcNat u₁ u₂ u₃)
    (nB := (omegaSrcFactor F G u₁ u₂ u₃).hom)
    (nC := (omegaTgtFactor F G u₁ u₂ u₃).hom)
    (nD := (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgtNat u₁ u₂ u₃)
    (i₀ := (compOmegaExpand F G f g h).hom)
    (i₁ := (compOmegaExpand F G f' g' h').hom)
    (j₀ := (compOmegaMiddle F G f g h).hom)
    (j₁ := (compOmegaMiddle F G f' g' h').hom)
    (k₀ := (compOmegaCollapse F G f g h).hom)
    (k₁ := (compOmegaCollapse F G f' g' h').hom)
    (omegaExpand_naturality F G u₁ u₂ u₃)
    (omegaMiddle_naturality F G u₁ u₂ u₃)
    (omegaCollapse_naturality F G u₁ u₂ u₃)

end TrihomCells

end Tricategory

end CategoryTheory
