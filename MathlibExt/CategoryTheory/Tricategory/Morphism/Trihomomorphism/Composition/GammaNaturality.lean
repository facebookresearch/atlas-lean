/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
Contributor: Avocado
-/

module

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Cells
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Interchange
import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.NaturalityTools

/-!
# Trihomomorphism composition — naturality of the composite `γ`

Gurski *An algebraic theory of tricategories*, Section 4.1.

Naturality of the composite `γ` for trihomomorphisms.

-/

@[expose] public section

namespace CategoryTheory.Tricategory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData TricategoryCells
open TrihomData
open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

namespace TrihomData

/-- The two-factor pasting computing composite `χ`-naturality in the special case
of a left whiskering by a 1-cell, obtained from `G.chiNatWhiskerLeft` followed by
`G.mapSquare` of `F.chiNatWhiskerLeft`. -/
private def compChiNatWhiskerLeftPasting (F : TrihomData S T)
    (G : TrihomData T U) {a b c : S} (h : a ⟶ b)
    {g g' : b ⟶ c} (u : g ⟶ g') :
    ((comp F G).map₁ h ◁ₜ (comp F G).map₂ u) ≫
        (comp F G).chiApp h g' ≅
      (comp F G).chiApp h g ≫ (comp F G).map₂ (h ◁ₜ u) := by
  let e := Bicategory.twoFactorNaturalityIso
    (G.chiNatWhiskerLeft (F.map₁ h) (F.map₂ u))
    (G.mapSquare (F.chiNatWhiskerLeft h u))
  convert e using 1
  <;> simp only [comp_obj, comp_map₁, comp_map₂, comp_chiApp]
  <;> rfl

/-- HEq bridge from the typed pasting to the raw two-factor Iso.

The typed pasting `compChiNatWhiskerLeftPasting` has endpoints using
`(comp F G).map₁`, `(comp F G).map₂`, `(comp F G).chiApp`, while the public
`TrihomData.comp_chiNatWhiskerLeft` from `Cells` is stated as an `HEq` to the
raw `Bicategory.twoFactorNaturalityIso` built from `G.chiNatWhiskerLeft` and
`G.mapSquare (F.chiNatWhiskerLeft)`.  This bridge pins the endpoint equalities
explicitly via `comp_chiApp` and casts, then uses `cast_heq`. -/
private lemma compChiNatWhiskerLeftPasting_heq (F : TrihomData S T)
    (G : TrihomData T U) {a b c : S} (h : a ⟶ b)
    {g g' : b ⟶ c} (u : g ⟶ g') :
    HEq (compChiNatWhiskerLeftPasting F G h u)
      (Bicategory.twoFactorNaturalityIso
        (G.chiNatWhiskerLeft (F.map₁ h) (F.map₂ u))
        (G.mapSquare (F.chiNatWhiskerLeft h u))) := by
  unfold compChiNatWhiskerLeftPasting
  let n := Bicategory.twoFactorNaturalityIso
    (G.chiNatWhiskerLeft (F.map₁ h) (F.map₂ u))
    (G.mapSquare (F.chiNatWhiskerLeft h u))
  let Y := (G.map₁ (F.map₁ h) ◁ₜ G.map₂ (F.map₂ u)) ≫
    G.chiApp (F.map₁ h) (F.map₁ g') ≫ G.map₂ (F.chiApp h g')
  let Y' := ((comp F G).map₁ h ◁ₜ (comp F G).map₂ u) ≫
    (comp F G).chiApp h g'
  let Z := (G.chiApp (F.map₁ h) (F.map₁ g) ≫ G.map₂ (F.chiApp h g)) ≫
    G.map₂ (F.map₂ (h ◁ₜ u))
  let Z' := (comp F G).chiApp h g ≫ (comp F G).map₂ (h ◁ₜ u)
  have hY : Y = Y' := by
    dsimp only [Y, Y']
    rw [comp_chiApp]
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z']
    rw [comp_chiApp]
    rfl
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  set_option backward.isDefEq.respectTransparency false in
    change HEq (cast hType n) n
  exact cast_heq _ _

/-- Composite `χ`-naturality at a left whiskering equals the two-factor pasting.

This is the whiskering specialization of `comp_chiNat` needed by
`gammaExpand_naturality`, stated so that no client has to unfold `comp`. -/
private lemma comp_chiNatWhiskerLeft_eq (F : TrihomData S T)
    (G : TrihomData T U) {a b c : S} (h : a ⟶ b)
    {g g' : b ⟶ c} (u : g ⟶ g') :
    (comp F G).chiNatWhiskerLeft h u =
      compChiNatWhiskerLeftPasting F G h u := by
  apply eq_of_heq
  exact HEq.trans (_root_.CategoryTheory.Tricategory.TrihomData.comp_chiNatWhiskerLeft F G h u)
    (compChiNatWhiskerLeftPasting_heq F G h u).symm

end TrihomData

namespace TrihomCells

universe wB vB uB wC vC uC wD vD uD

private lemma fourFactorReassocNaturality
    {B : Type uB} [Bicategory.{wB, vB} B]
    {s₀ s₁ s₂ s₃ s₄ s₅ t₁ t₂ t₃ t₄ : B}
    {X : s₀ ⟶ s₁} {Y : t₄ ⟶ s₅}
    {A₁ : s₁ ⟶ s₂} {A₀ : s₀ ⟶ t₁} {W : t₁ ⟶ s₂}
    {B₁ : s₂ ⟶ s₃} {B₀ : t₁ ⟶ t₂} {V : t₂ ⟶ s₃}
    {C₁ : s₃ ⟶ s₄} {C₀ : t₂ ⟶ t₃} {R : t₃ ⟶ s₄}
    {D₁ : s₄ ⟶ s₅} {D₀ : t₃ ⟶ t₄}
    (nA : X ≫ A₁ ≅ A₀ ≫ W)
    (nB : W ≫ B₁ ≅ B₀ ≫ V)
    (nC : V ≫ C₁ ≅ C₀ ≫ R)
    (nD : R ≫ D₁ ≅ D₀ ≫ Y) :
    (Bicategory.twoFactorNaturalityIso nA
        (Bicategory.twoFactorNaturalityIso
          (Bicategory.twoFactorNaturalityIso nB nC) nD)).hom ≫
        ((whiskerLeftIso A₀ (α_ B₀ C₀ D₀) ≪≫
          (α_ A₀ B₀ (C₀ ≫ D₀)).symm).hom ▷ Y) =
      (X ◁ (whiskerLeftIso A₁ (α_ B₁ C₁ D₁) ≪≫
          (α_ A₁ B₁ (C₁ ≫ D₁)).symm).hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (Bicategory.twoFactorNaturalityIso nA nB)
          (Bicategory.twoFactorNaturalityIso nC nD)).hom := by
  dsimp [Bicategory.twoFactorNaturalityIso]
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  bicategory


private def gammaTgtNatIso (F : TrihomCells S T) {a b : S}
    {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (F.obj a) ◁ₜ F.map₂ u) ≫ F.gammaTgt f' ≅
      F.gammaTgt f ≫ F.map₂ u :=
  lUnitNat (F.map₂ u)


private lemma gammaTgtNatIso_hom (F : TrihomCells S T) {a b : S}
    {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaTgtNatIso F u).hom = F.gammaTgtNat u := by
  unfold gammaTgtNatIso TrihomData.gammaTgtNat
  rfl

/-- Raw three-factor mapping theorem specialized to the source pasting of `γ`. -/
private theorem map_gammaSrcNatIso_raw (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let n :=
      Bicategory.twoFactorNaturalityIso
        (squareTensorRight (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u))
        (Bicategory.twoFactorNaturalityIso
          (F.chiNatWhiskerLeft (𝟙 a) u)
          (F.mapSquare (lUnitNat u)));
    let split :=
      (G.homPf (F.obj a) (F.obj b)).mapComp
          (F.iotaApp a ▷ₜ F.map₁ f)
          (F.chiApp (𝟙 a) f ≫ F.map₂ (lUnit₂ f)) ≪≫
        whiskerLeftIso
          ((G.homPf (F.obj a) (F.obj b)).map (F.iotaApp a ▷ₜ F.map₁ f))
          ((G.homPf (F.obj a) (F.obj b)).mapComp
            (F.chiApp (𝟙 a) f) (F.map₂ (lUnit₂ f)));
    let split' :=
      (G.homPf (F.obj a) (F.obj b)).mapComp
          (F.iotaApp a ▷ₜ F.map₁ f')
          (F.chiApp (𝟙 a) f' ≫ F.map₂ (lUnit₂ f')) ≪≫
        whiskerLeftIso
          ((G.homPf (F.obj a) (F.obj b)).map (F.iotaApp a ▷ₜ F.map₁ f'))
          ((G.homPf (F.obj a) (F.obj b)).mapComp
            (F.chiApp (𝟙 a) f') (F.map₂ (lUnit₂ f')));
    ((G.homPf (F.obj a) (F.obj b)).mapSquare n).hom ≫
        split.hom ▷ (G.homPf (F.obj a) (F.obj b)).map (F.map₂ u) =
      (G.homPf (F.obj a) (F.obj b)).map (𝟙 (𝟙 (F.obj a)) ⊗ₜ F.map₂ u) ◁
        split'.hom ≫
        (Bicategory.twoFactorNaturalityIso
          ((G.homPf (F.obj a) (F.obj b)).mapSquare
            (squareTensorRight (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u)))
          (Bicategory.twoFactorNaturalityIso
            ((G.homPf (F.obj a) (F.obj b)).mapSquare
              (F.chiNatWhiskerLeft (𝟙 a) u))
            ((G.homPf (F.obj a) (F.obj b)).mapSquare
              (F.mapSquare (lUnitNat u))))).hom :=
  Pseudofunctor.map_threeFactorNaturalityIso
    (G.homPf (F.obj a) (F.obj b))
    (squareTensorRight
      (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u))
    (F.chiNatWhiskerLeft (𝟙 a) u)
    (F.mapSquare (lUnitNat u))

/-- The unit/composition prefix `ι^G ▷ - ≫ χ^G` of `G` at `F.map₁ f`, common to
both endpoints of `G` applied to `F.gamma f`. -/
private def gammaPrefix (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    𝟙 (G.obj (F.obj a)) ≫ G.map₁ (F.map₁ f) ⟶
      G.map₁ (𝟙 (F.obj a) ≫ F.map₁ f) :=
  (G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f)) ≫
    G.chiApp (𝟙 (F.obj a)) (F.map₁ f)

/-- Naturality of `gammaPrefix`, as the two-factor pasting of `slideIota` for `G`
and `G.chiNatWhiskerLeft`. -/
private def gammaPrefixNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫ gammaPrefix F G f' ≅
      gammaPrefix F G f ≫ G.map₂ (𝟙 (F.obj a) ◁ₜ F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (TrihomData.slideIota (G.iotaApp (F.obj a)))
      (G.map₂ (F.map₂ u)))
    (G.chiNatWhiskerLeft (𝟙 (F.obj a)) (F.map₂ u))

/-- The middle stage of `compGamma`: the prefix of `G` followed by `G` applied to
`F.gammaSrc`. -/
private def gammaBeforeF (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    𝟙 (G.obj (F.obj a)) ≫ G.map₁ (F.map₁ f) ⟶ G.map₁ (F.map₁ f) :=
  gammaPrefix F G f ≫ G.map₂ (F.gammaSrc f)

/-- Naturality of `gammaBeforeF`. -/
private def gammaBeforeFNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫ gammaBeforeF F G f' ≅
      gammaBeforeF F G f ≫ G.map₂ (F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso (gammaPrefixNat F G u)
    (G.mapSquare (TrihomData.gammaSrcNatIso F.toTrihomData u))

private def gammaAfterF (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    𝟙 (G.obj (F.obj a)) ≫ G.map₁ (F.map₁ f) ⟶ G.map₁ (F.map₁ f) :=
  gammaPrefix F G f ≫ G.map₂ (F.gammaTgt f)

private def gammaAfterFNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫ gammaAfterF F G f' ≅
      gammaAfterF F G f ≫ G.map₂ (F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso (gammaPrefixNat F G u)
    (G.mapSquare (gammaTgtNatIso F u))

private lemma mapSquare_gamma_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.mapSquare (TrihomData.gammaSrcNatIso F.toTrihomData u)).hom ≫
        ((G.map₃Iso (F.gamma f)).hom ▷ G.map₂ (F.map₂ u)) =
      (G.map₂ (𝟙 (F.obj a) ◁ₜ F.map₂ u) ◁ (G.map₃Iso (F.gamma f')).hom) ≫
        (G.mapSquare (gammaTgtNatIso F u)).hom := by
  have h : (TrihomData.gammaSrcNatIso F.toTrihomData u).hom ≫ ((F.gamma f).hom ▷ F.map₂ u) =
      ((𝟙 (F.obj a) ◁ₜ F.map₂ u) ◁ (F.gamma f').hom) ≫
        (gammaTgtNatIso F u).hom := by
    rw [TrihomData.gammaSrcNatIso_hom F.toTrihomData u, gammaTgtNatIso_hom]
    exact (F.gamma_naturality u).symm
  exact (G.homPf (F.obj a) (F.obj b)).mapSquare_hom_congr
    (TrihomData.gammaSrcNatIso F.toTrihomData u) (gammaTgtNatIso F u) (F.gamma f) (F.gamma f') h

/-- Three mapped factors making up `G.map₂ (F.gammaSrc f)`. -/
private def gammaMappedSrc (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) : G.map₁ (𝟙 (F.obj a) ≫ F.map₁ f) ⟶
      G.map₁ (F.map₁ f) :=
  G.map₂ (F.iotaApp a ▷ₜ F.map₁ f) ≫
    G.map₂ (F.chiApp (𝟙 a) f) ≫ G.map₂ (F.map₂ (lUnit₂ f))

/-- Naturality of the split three mapped factors. -/
private def gammaMappedSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (𝟙 (F.obj a) ◁ₜ F.map₂ u) ≫ gammaMappedSrc F G f' ≅
      gammaMappedSrc F G f ≫ G.map₂ (F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso
    (G.mapSquare
      (squareTensorRight
        (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u)))
    (Bicategory.twoFactorNaturalityIso
      (G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u))
      (G.mapSquare (F.mapSquare (lUnitNat u))))

/-- The hom-pseudofunctor comparison splitting the mapped source into three factors. -/
private def gammaSrcSplit (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₂ (F.gammaSrc f) ≅ gammaMappedSrc F G f :=
  G.mapComp₃ (F.iotaApp a ▷ₜ F.map₁ f)
    (F.chiApp (𝟙 a) f) (F.map₂ (lUnit₂ f))

private lemma gammaSrcSplit_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaMappedSrcNat F G u).hom ≫
        ((gammaSrcSplit F G f).inv ▷ G.map₂ (F.map₂ u)) =
      (G.map₂ (𝟙 (F.obj a) ◁ₜ F.map₂ u) ◁
          (gammaSrcSplit F G f').inv) ≫
        (G.mapSquare (TrihomData.gammaSrcNatIso F.toTrihomData u)).hom := by
  have h := map_gammaSrcNatIso_raw F G u
  exact Bicategory.isoNaturalityInv
    (G.mapSquare (TrihomData.gammaSrcNatIso F.toTrihomData u)).hom
    (gammaMappedSrcNat F G u).hom
    (gammaSrcSplit F G f) (gammaSrcSplit F G f') h

private def gammaMappedBeforeF (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    𝟙 (G.obj (F.obj a)) ≫ G.map₁ (F.map₁ f) ⟶ G.map₁ (F.map₁ f) :=
  gammaPrefix F G f ≫ gammaMappedSrc F G f

private def gammaMappedBeforeFNat (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫ gammaMappedBeforeF F G f' ≅
      gammaMappedBeforeF F G f ≫ G.map₂ (F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso (gammaPrefixNat F G u)
    (gammaMappedSrcNat F G u)

private def gammaCollapse (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) : gammaMappedBeforeF F G f ≅ gammaBeforeF F G f :=
  Bicategory.twoFactorComparisonIso (Iso.refl (gammaPrefix F G f))
    (gammaSrcSplit F G f).symm

private lemma gammaCollapse_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaMappedBeforeFNat F G u).hom ≫
        ((gammaCollapse F G f).hom ▷ G.map₂ (F.map₂ u)) =
      ((𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) ◁
          (gammaCollapse F G f').hom) ≫
        (gammaBeforeFNat F G u).hom := by
  have hA :
      (gammaPrefixNat F G u).hom ≫
          ((Iso.refl (gammaPrefix F G f)).hom ▷
            G.map₂ (𝟙 (F.obj a) ◁ₜ F.map₂ u)) =
        (𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
            (Iso.refl (gammaPrefix F G f')).hom ≫
          (gammaPrefixNat F G u).hom := by simp
  have h := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl (gammaPrefix F G f)) (Iso.refl (gammaPrefix F G f'))
    (gammaSrcSplit F G f).symm (gammaSrcSplit F G f').symm
    (gammaPrefixNat F G u) (gammaPrefixNat F G u)
    (gammaMappedSrcNat F G u) (G.mapSquare (TrihomData.gammaSrcNatIso F.toTrihomData u))
    hA (gammaSrcSplit_naturality F G u)
  exact h

/-- Vary the fixed left-hand object of `sectR`.  This local copy keeps the
`gamma` proof module-independent from the higher-morphism tower, where the
same neutral construction is also used. -/
private def sectRVariation {B : Type uB} [Bicategory.{wB, vB} B]
    {C : Type uC} [Bicategory.{wC, vC} C] {b c : B} (m : b ⟶ c) :
    (Bicategory.Prod.sectR b C).toPseudofunctor ⟶
      (Bicategory.Prod.sectR c C).toPseudofunctor where
  app Y := (m, 𝟙 Y)
  naturality f := Iso.prod ((λ_ m) ≪≫ (ρ_ m).symm) ((ρ_ f) ≪≫ (λ_ f).symm)
  naturality_naturality η := by
    apply Prod.ext
    · change (𝟙 (𝟙 b) ▷ m) ≫ ((λ_ m).hom ≫ (ρ_ m).inv) =
        ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ 𝟙 (𝟙 c))
      bicategory
    · exact (StrongTrans.id (Pseudofunctor.id C)).naturality_naturality η
  naturality_id X := by
    apply Prod.ext
    · change ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ 𝟙 (𝟙 c)) =
        (𝟙 (𝟙 b) ▷ m) ≫ (λ_ m).hom ≫ (ρ_ m).inv
      bicategory
    · exact (StrongTrans.id (Pseudofunctor.id C)).naturality_id X
  naturality_comp f g := by
    apply Prod.ext
    · change ((λ_ m).hom ≫ (ρ_ m).inv) ≫ (m ◁ (ρ_ (𝟙 c)).inv) =
          ((ρ_ (𝟙 b)).inv ▷ m) ≫ (α_ (𝟙 b) (𝟙 b) m).hom ≫
          (𝟙 b ◁ ((λ_ m).hom ≫ (ρ_ m).inv)) ≫
          (α_ (𝟙 b) m (𝟙 c)).inv ≫
          (((λ_ m).hom ≫ (ρ_ m).inv) ▷ 𝟙 c) ≫
          (α_ m (𝟙 c) (𝟙 c)).hom
      bicategory
    · exact (StrongTrans.id (Pseudofunctor.id C)).naturality_comp f g

private def gammaCoreEta (F : TrihomCells S T) {a b : S} :
    (F.homPf a b).comp
        (Bicategory.Prod.sectR (𝟙 (F.obj a)) (F.obj a ⟶ F.obj b)).toPseudofunctor ⟶
      (F.homPf a b).comp
        (Bicategory.Prod.sectR (F.map₁ (𝟙 a)) (F.obj a ⟶ F.obj b)).toPseudofunctor :=
  Pseudofunctor.pfWhiskerLeft (F.homPf a b)
    (sectRVariation (C := F.obj a ⟶ F.obj b) (F.iotaApp a))

private def gammaCoreRawSrc (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
  G.map₁ (𝟙 (F.obj a)) ≫ G.map₁ (F.map₁ f) ⟶
      G.map₁ (F.map₁ (𝟙 a) ≫ F.map₁ f) :=
  (G.map₂ (F.iotaApp a) ⊗ₜ G.map₂ (𝟙 (F.map₁ f))) ≫
    G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)

private def gammaCoreRawTgt (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₁ (𝟙 (F.obj a)) ≫ G.map₁ (F.map₁ f) ⟶
      G.map₁ (F.map₁ (𝟙 a) ≫ F.map₁ f) :=
  G.chiApp (𝟙 (F.obj a)) (F.map₁ f) ≫
    G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)

private def gammaCoreRaw (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) : gammaCoreRawSrc F G f ≅ gammaCoreRawTgt F G f :=
  G.chiNat (F.iotaApp a) (𝟙 (F.map₁ f))

private def gammaCoreRawSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₂ (𝟙 (𝟙 (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) ≫
        gammaCoreRawSrc F G f' ≅
      gammaCoreRawSrc F G f ≫
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) := by
  let e := (Pseudofunctor.hcomp (gammaCoreEta F)
    (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).naturality u
  have hmap₀ :
      (Bicategory.Prod.sectR (𝟙 (F.obj a)) (F.obj a ⟶ F.obj b)).map
          (F.map₂ u) = (𝟙 (𝟙 (F.obj a)), F.map₂ u) := by rfl
  have hmap₁ :
      (Bicategory.Prod.sectR (F.map₁ (𝟙 a)) (F.obj a ⟶ F.obj b)).map
          (F.map₂ u) = (𝟙 (F.map₁ (𝟙 a)), F.map₂ u) := by rfl
  have hobj₀ (g : a ⟶ b) :
      (Bicategory.Prod.sectR (𝟙 (F.obj a)) (F.obj a ⟶ F.obj b)).obj
          (F.map₁ g) = (𝟙 (F.obj a), F.map₁ g) := by rfl
  have hobj₁ (g : a ⟶ b) :
      (Bicategory.Prod.sectR (F.map₁ (𝟙 a)) (F.obj a ⟶ F.obj b)).obj
          (F.map₁ g) = (F.map₁ (𝟙 a), F.map₁ g) := by rfl
  dsimp [gammaCoreEta, Pseudofunctor.pfWhiskerLeft,
    Pseudofunctor.pfWhiskerRight, sectRVariation] at e
  rw! (castMode := .all) [hmap₀, hmap₁, hobj₀, hobj₁] at e
  rw! (castMode := .all) [hobj₀ f'] at e
  exact e

private def gammaCoreRawTgtNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₂ (𝟙 (𝟙 (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) ≫
        gammaCoreRawTgt F G f' ≅
      gammaCoreRawTgt F G f ≫
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) := by
  exact Bicategory.twoFactorNaturalityIso
    (G.chiNat (𝟙 (𝟙 (F.obj a))) (F.map₂ u))
    (G.mapSquare
      (squareTensorRight
        (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u)))

private lemma gammaCoreRawTgtNat_hom (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    ((Pseudofunctor.hcomp' (gammaCoreEta F)
      (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).naturality u).hom =
        (gammaCoreRawTgtNat F G u).hom := by
  change
    (Bicategory.twoFactorNaturalityIso
      ((Pseudofunctor.pfWhiskerLeft
        ((F.homPf a b).comp
          (Bicategory.Prod.sectR (𝟙 (F.obj a))
            (F.obj a ⟶ F.obj b)).toPseudofunctor)
        (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).naturality u)
      (Pseudofunctor.rwNat (gammaCoreEta F)
        (chiTgt G.obj G.homPf (F.obj a) (F.obj a) (F.obj b)) u)).hom =
      (Bicategory.twoFactorNaturalityIso
        (G.chiNat (𝟙 (𝟙 (F.obj a))) (F.map₂ u))
        (G.mapSquare
          (squareTensorRight
            (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u)))).hom
  congr 1
  congr 1
  apply Iso.ext
  have hmap₀ :
      ((F.homPf a b).comp
        (Bicategory.Prod.sectR (𝟙 (F.obj a))
          (F.obj a ⟶ F.obj b)).toPseudofunctor).map u =
        (𝟙 (𝟙 (F.obj a)), F.map₂ u) := by rfl
  have hmap₁ :
      ((F.homPf a b).comp
        (Bicategory.Prod.sectR (F.map₁ (𝟙 a))
          (F.obj a ⟶ F.obj b)).toPseudofunctor).map u =
        (𝟙 (F.map₁ (𝟙 a)), F.map₂ u) := by rfl
  have hobj (g : a ⟶ b) : (F.homPf a b).obj g = F.map₁ g := by rfl
  have hFmap : (F.homPf a b).map u = F.map₂ u := by rfl
  simp only [Pseudofunctor.rwNat, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.comp_mapComp_inv_component,
    Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.comp_map₂', Pseudofunctor.map₂Iso_hom',
    TrihomData.mapSquare]
  dsimp only [TrihomData.map₂, gammaCoreEta,
    Pseudofunctor.pfWhiskerLeft, sectRVariation, squareTensorRight]
  rw! (castMode := .all) [hmap₀, hmap₁, hobj]
  rw! (castMode := .all) [hobj, hFmap]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂_comp,
      Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma gammaCoreRawSrcNat_hom (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    ((Pseudofunctor.hcomp (gammaCoreEta F)
      (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).naturality u).hom =
        (gammaCoreRawSrcNat F G u).hom := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma gammaCoreRaw_interchanger_app_hom (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} (g : a ⟶ b) :
    (Pseudofunctor.interchanger (gammaCoreEta F)
      (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).hom.as.app g =
        (gammaCoreRaw F G g).hom := by
  rfl

private lemma gammaCoreEtaRight_map_src (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (((F.homPf a b).comp
      (Bicategory.Prod.sectR (𝟙 (F.obj a))
        (F.obj a ⟶ F.obj b)).toPseudofunctor).comp
      (chiSrc G.obj G.homPf (F.obj a) (F.obj a) (F.obj b))).map u =
        (G.map₂ (𝟙 (𝟙 (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) := by
  rfl

private lemma gammaCoreChiLeft_map_tgt (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (((F.homPf a b).comp
      (Bicategory.Prod.sectR (F.map₁ (𝟙 a))
        (F.obj a ⟶ F.obj b)).toPseudofunctor).comp
      (chiTgt G.obj G.homPf (F.obj a) (F.obj a) (F.obj b))).map u =
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) := by
  rfl

private lemma gammaCoreRaw_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreRawSrcNat F G u).hom ≫
        ((gammaCoreRaw F G f).hom ▷
          G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)) =
      ((G.map₂ (𝟙 (𝟙 (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) ◁
          (gammaCoreRaw F G f').hom) ≫
        (gammaCoreRawTgtNat F G u).hom := by
  have key :=
    (Pseudofunctor.interchanger (gammaCoreEta F)
      (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).hom.as.naturality u
  rw [← gammaCoreRawTgtNat_hom F G u]
  rw [← gammaCoreRawSrcNat_hom F G u]
  rw [← gammaCoreRaw_interchanger_app_hom F G f,
    ← gammaCoreRaw_interchanger_app_hom F G f']
  set_option backward.isDefEq.respectTransparency false in
    change
      ((Pseudofunctor.hcomp (gammaCoreEta F)
        (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).naturality u).hom ≫
          ((Pseudofunctor.interchanger (gammaCoreEta F)
            (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).hom.as.app f ▷
            (((F.homPf a b).comp
              (Bicategory.Prod.sectR (F.map₁ (𝟙 a))
                (F.obj a ⟶ F.obj b)).toPseudofunctor).comp
              (chiTgt G.obj G.homPf
                (F.obj a) (F.obj a) (F.obj b))).map u) =
        ((((F.homPf a b).comp
          (Bicategory.Prod.sectR (𝟙 (F.obj a))
            (F.obj a ⟶ F.obj b)).toPseudofunctor).comp
          (chiSrc G.obj G.homPf
            (F.obj a) (F.obj a) (F.obj b))).map u ◁
            (Pseudofunctor.interchanger (gammaCoreEta F)
              (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).hom.as.app f') ≫
          ((Pseudofunctor.hcomp' (gammaCoreEta F)
            (G.chi (F.obj a) (F.obj a) (F.obj b)).hom).naturality u).hom
  exact key.symm

private def gammaCoreSourceCompare (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f)) ≅
      (G.map₂ (F.iotaApp a) ⊗ₜ G.map₂ (𝟙 (F.map₁ f))) :=
  comp'.map₂Iso
    ((Iso.refl (G.map₂ (F.iotaApp a))).prod (G.mapId₂ (F.map₁ f)).symm)

private def gammaCorePastingCompare (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f)) ≫
        G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f) ≅
      gammaCoreRawSrc F G f :=
  whiskerRightIso (gammaCoreSourceCompare F G f)
    (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f))

private def gammaCoreBoundaryCompare (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≅
      (G.map₂ (𝟙 (𝟙 (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) :=
  comp'.map₂Iso
    ((G.mapId₂ (𝟙 (F.obj a))).symm.prod (Iso.refl (G.map₂ (F.map₂ u))))

private def gammaCore (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f)) ≫
        G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f) ≅
      gammaCoreRawTgt F G f :=
  gammaCorePastingCompare F G f ≪≫ gammaCoreRaw F G f

private def gammaCoreMidSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫
        gammaCoreRawSrc F G f' ≅
      gammaCoreRawSrc F G f ≫
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) :=
  Bicategory.twoFactorComparisonIso
      (gammaCoreBoundaryCompare F G u) (Iso.refl (gammaCoreRawSrc F G f')) ≪≫
    gammaCoreRawSrcNat F G u

private def gammaCoreMidTgtNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫
        gammaCoreRawTgt F G f' ≅
      gammaCoreRawTgt F G f ≫
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) :=
  Bicategory.twoFactorComparisonIso
      (gammaCoreBoundaryCompare F G u) (Iso.refl (gammaCoreRawTgt F G f')) ≪≫
    gammaCoreRawTgtNat F G u

private def gammaCoreSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫
        ((G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f')) ≫
          G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≅
      ((G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f)) ≫
          G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)) ≫
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) :=
  Bicategory.twoFactorComparisonIso
      (Iso.refl (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)))
      (gammaCorePastingCompare F G f') ≪≫
    gammaCoreMidSrcNat F G u ≪≫
    (Bicategory.twoFactorComparisonIso
      (gammaCorePastingCompare F G f)
      (Iso.refl (G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)))).symm

private def gammaCoreTgtNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫
        gammaCoreRawTgt F G f' ≅
      gammaCoreRawTgt F G f ≫
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) :=
  gammaCoreMidTgtNat F G u

private lemma gammaCorePastingCompare_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreSrcNat F G u).hom ≫
        ((gammaCorePastingCompare F G f).hom ▷
          G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)) =
      ((G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (gammaCorePastingCompare F G f').hom) ≫
        (gammaCoreMidSrcNat F G u).hom := by
  unfold gammaCoreSrcNat
  simp only [Iso.trans_hom, Iso.symm_hom,
    Bicategory.twoFactorComparisonIso,
    Category.assoc]
  simp

private lemma gammaCoreRawRebased_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreMidSrcNat F G u).hom ≫
        ((gammaCoreRaw F G f).hom ▷
          G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)) =
      ((G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (gammaCoreRaw F G f').hom) ≫
        (gammaCoreMidTgtNat F G u).hom := by
  unfold gammaCoreMidSrcNat gammaCoreMidTgtNat
  simp only [Iso.trans_hom, Bicategory.twoFactorComparisonIso,
    Category.assoc]
  rw [← Category.assoc, gammaCoreRaw_naturality F G u]
  simp only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Iso.refl_hom, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]
  exact (Bicategory.whisker_exchange_assoc
    (gammaCoreBoundaryCompare F G u).hom (gammaCoreRaw F G f').hom
    (gammaCoreRawTgtNat F G u).hom).symm

private lemma gammaCore_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreSrcNat F G u).hom ≫
        ((gammaCore F G f).hom ▷
          G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)) =
      ((G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (gammaCore F G f').hom) ≫
        (gammaCoreTgtNat F G u).hom := by
  unfold gammaCore gammaCoreTgtNat
  simp only [Iso.trans_hom, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc, gammaCorePastingCompare_naturality F G u]
  simp only [Category.assoc]
  rw [gammaCoreRawRebased_naturality F G u]

private def gammaCoreStdTgtNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫
        gammaCoreRawTgt F G f' ≅
      gammaCoreRawTgt F G f ≫
        G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso
    (G.chiNatWhiskerLeft (𝟙 (F.obj a)) (F.map₂ u))
    (G.mapSquare
      (squareTensorRight
        (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u)))

private lemma gammaCoreMidTgtNat_eq_std (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    gammaCoreMidTgtNat F G u = gammaCoreStdTgtNat F G u := by
  apply Iso.ext
  let k := gammaCoreBoundaryCompare F G u
  let nA := G.chiNat (𝟙 (𝟙 (F.obj a))) (F.map₂ u)
  let mA := G.chiNatWhiskerLeft (𝟙 (F.obj a)) (F.map₂ u)
  let nB := G.mapSquare
    (squareTensorRight
      (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u))
  let j := Iso.refl (G.map₂ ((𝟙 (𝟙 (F.obj a))) ⊗ₜ F.map₂ u))
  have hA :
      (k.hom ▷ G.chiApp (𝟙 (F.obj a)) (F.map₁ f')) ≫ nA.hom =
        mA.hom ≫ (G.chiApp (𝟙 (F.obj a)) (F.map₁ f) ◁ j.hom) := by
    dsimp only [k, nA, mA, j, TrihomData.chiNatWhiskerLeft]
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom,
      Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id]
    bicategory
  have hB :
      (j.hom ▷ G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')) ≫ nB.hom =
        nB.hom := by
    dsimp only [j]
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Category.id_comp]
  have hcompare :
      (Bicategory.twoFactorComparisonIso k
        (Iso.refl (gammaCoreRawTgt F G f'))).hom =
        (whiskerRightIso k (gammaCoreRawTgt F G f')).hom := by
    simp only [Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id]
  unfold gammaCoreMidTgtNat gammaCoreStdTgtNat
  rw [Iso.trans_hom, hcompare]
  exact Bicategory.twoFactorNaturalityIso_congr_source
    k j nA mA nB nB hA hB

private lemma gammaCore_naturality_std (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreSrcNat F G u).hom ≫
        ((gammaCore F G f).hom ▷
          G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)) =
      ((G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (gammaCore F G f').hom) ≫
        (gammaCoreStdTgtNat F G u).hom := by
  rw [← gammaCoreMidTgtNat_eq_std F G u]
  exact gammaCore_naturality F G u

private def gammaCoreTail (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₁ (F.map₁ (𝟙 a) ≫ F.map₁ f) ⟶ G.map₁ (F.map₁ f) :=
  G.map₂ (F.chiApp (𝟙 a) f) ≫ G.map₂ (F.map₂ (lUnit₂ f))

private def gammaCoreTailNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) ≫ gammaCoreTail F G f' ≅
      gammaCoreTail F G f ≫ G.map₂ (F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso
    (G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u))
    (G.mapSquare (F.mapSquare (lUnitNat u)))

private def gammaCoreOuter (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    𝟙 (G.obj (F.obj a)) ≫ G.map₁ (F.map₁ f) ⟶
      G.map₁ (𝟙 (F.obj a)) ≫ G.map₁ (F.map₁ f) :=
  G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f)

private def gammaCoreOuterNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≫
        gammaCoreOuter F G f' ≅
      gammaCoreOuter F G f ≫
        (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) :=
  squareTensorRight
    (TrihomData.slideIota (G.iotaApp (F.obj a)))
    (G.map₂ (F.map₂ u))

private def gammaCoreContext (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    gammaCoreOuter F G f ≫
        (((G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f)) ≫
            G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)) ≫
          gammaCoreTail F G f) ≅
      gammaCoreOuter F G f ≫
        ((G.chiApp (𝟙 (F.obj a)) (F.map₁ f) ≫
            G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)) ≫
          gammaCoreTail F G f) :=
  Bicategory.twoFactorComparisonIso (Iso.refl (gammaCoreOuter F G f))
    (Bicategory.twoFactorComparisonIso (gammaCore F G f)
      (Iso.refl (gammaCoreTail F G f)))

private def gammaCoreContextSrcNat (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :=
  Bicategory.twoFactorNaturalityIso (gammaCoreOuterNat F G u)
    (Bicategory.twoFactorNaturalityIso
      (gammaCoreSrcNat F G u) (gammaCoreTailNat F G u))

private def gammaCoreContextTgtNat (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :=
  Bicategory.twoFactorNaturalityIso (gammaCoreOuterNat F G u)
    (Bicategory.twoFactorNaturalityIso
      (gammaCoreStdTgtNat F G u) (gammaCoreTailNat F G u))

private lemma gammaCoreContext_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreContextSrcNat F G u).hom ≫
        ((gammaCoreContext F G f).hom ▷ G.map₂ (F.map₂ u)) =
      ((𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) ◁
          (gammaCoreContext F G f').hom) ≫
        (gammaCoreContextTgtNat F G u).hom := by
  have hTail :
      (gammaCoreTailNat F G u).hom ≫
          ((Iso.refl (gammaCoreTail F G f)).hom ▷ G.map₂ (F.map₂ u)) =
        (G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u) ◁
            (Iso.refl (gammaCoreTail F G f')).hom) ≫
          (gammaCoreTailNat F G u).hom := by simp
  have hInner := Bicategory.twoFactorNaturalityIso_congr
    (gammaCore F G f) (gammaCore F G f')
    (Iso.refl (gammaCoreTail F G f))
    (Iso.refl (gammaCoreTail F G f'))
    (gammaCoreSrcNat F G u) (gammaCoreStdTgtNat F G u)
    (gammaCoreTailNat F G u) (gammaCoreTailNat F G u)
    (gammaCore_naturality_std F G u) hTail
  have hOuter :
      (gammaCoreOuterNat F G u).hom ≫
          ((Iso.refl (gammaCoreOuter F G f)).hom ▷
            (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u))) =
        (𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
            (Iso.refl (gammaCoreOuter F G f')).hom ≫
          (gammaCoreOuterNat F G u).hom := by simp
  exact Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl (gammaCoreOuter F G f))
    (Iso.refl (gammaCoreOuter F G f'))
    (Bicategory.twoFactorComparisonIso (gammaCore F G f)
      (Iso.refl (gammaCoreTail F G f)))
    (Bicategory.twoFactorComparisonIso (gammaCore F G f')
      (Iso.refl (gammaCoreTail F G f')))
    (gammaCoreOuterNat F G u) (gammaCoreOuterNat F G u)
    (Bicategory.twoFactorNaturalityIso
      (gammaCoreSrcNat F G u) (gammaCoreTailNat F G u))
    (Bicategory.twoFactorNaturalityIso
      (gammaCoreStdTgtNat F G u) (gammaCoreTailNat F G u))
    hOuter hInner

private def gammaCoreContextSourceCompare (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} (f : a ⟶ b) :
    gammaCoreOuter F G f ≫
        (((G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f)) ≫
            G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)) ≫
          gammaCoreTail F G f) ≅
      gammaCoreOuter F G f ≫
        (gammaCoreRawSrc F G f ≫ gammaCoreTail F G f) :=
  Bicategory.twoFactorComparisonIso (Iso.refl (gammaCoreOuter F G f))
    (Bicategory.twoFactorComparisonIso (gammaCorePastingCompare F G f)
      (Iso.refl (gammaCoreTail F G f)))

private def gammaCoreContextRawSrcNat (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :=
  Bicategory.twoFactorNaturalityIso (gammaCoreOuterNat F G u)
    (Bicategory.twoFactorNaturalityIso
      (gammaCoreMidSrcNat F G u) (gammaCoreTailNat F G u))

private def gammaCoreStdSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :=
  Bicategory.twoFactorNaturalityIso
    (squareTensorRight
      (TrihomData.slideIota (G.map₂ (F.iotaApp a)))
      (G.map₂ (F.map₂ u)))
    (G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u))

private def gammaCoreEtaRight (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} :=
  Pseudofunctor.pfWhiskerRight (gammaCoreEta F)
    (chiSrc G.obj G.homPf (F.obj a) (F.obj a) (F.obj b))

set_option backward.isDefEq.respectTransparency false in
private def gammaCoreEtaRightNat (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₂ (𝟙 (𝟙 (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) ≫
        (G.map₂ (F.iotaApp a) ⊗ₜ G.map₂ (𝟙 (F.map₁ f'))) ≅
      (G.map₂ (F.iotaApp a) ⊗ₜ G.map₂ (𝟙 (F.map₁ f))) ≫
        (G.map₂ (𝟙 (F.map₁ (𝟙 a))) ⊗ₜ G.map₂ (F.map₂ u)) :=
  (gammaCoreEtaRight F G).naturality u

private def gammaCoreChiLeft (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} :=
  Pseudofunctor.pfWhiskerLeft
    ((F.homPf a b).comp
      (Bicategory.Prod.sectR (F.map₁ (𝟙 a))
        (F.obj a ⟶ F.obj b)).toPseudofunctor)
    (G.chi (F.obj a) (F.obj a) (F.obj b)).hom

private def gammaCoreNativeSrcNat (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :=
  Bicategory.twoFactorNaturalityIso
    (gammaCoreEtaRightNat F G u)
    ((gammaCoreChiLeft F G).naturality u)

@[simp] private lemma gammaCoreEtaRight_app (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} (f : a ⟶ b) :
    (gammaCoreEtaRight F G).app f =
      (G.map₂ (F.iotaApp a) ⊗ₜ G.map₂ (𝟙 (F.map₁ f))) := by
  rfl

private lemma gammaCoreEtaRight_map_tgt (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (((F.homPf a b).comp
      (Bicategory.Prod.sectR (F.map₁ (𝟙 a))
        (F.obj a ⟶ F.obj b)).toPseudofunctor).comp
      (chiSrc G.obj G.homPf (F.obj a) (F.obj a) (F.obj b))).map u =
        (G.map₂ (𝟙 (F.map₁ (𝟙 a))) ⊗ₜ G.map₂ (F.map₂ u)) := by
  rfl

@[simp] private lemma gammaCoreChiLeft_app (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} (f : a ⟶ b) :
    (gammaCoreChiLeft F G).app f =
      G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f) := by
  rfl

private def gammaCoreInnerBoundaryCompare (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₁ (F.map₁ (𝟙 a)) ◁ₜ G.map₂ (F.map₂ u)) ≅
      (G.map₂ (𝟙 (F.map₁ (𝟙 a))) ⊗ₜ G.map₂ (F.map₂ u)) :=
  comp'.map₂Iso
    ((G.mapId₂ (F.map₁ (𝟙 a))).symm.prod
      (Iso.refl (G.map₂ (F.map₂ u))))

private lemma gammaCoreChiLeft_source_face (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    ((gammaCoreInnerBoundaryCompare F G u).hom ▷
        G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
      ((gammaCoreChiLeft F G).naturality u).hom =
        (G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)).hom := by
  unfold gammaCoreInnerBoundaryCompare gammaCoreChiLeft
    TrihomData.chiNatWhiskerLeft
  rfl

set_option backward.isDefEq.respectTransparency false in
private def gammaCoreEtaMappedNat (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f')) from
        (G.map₂ (𝟙 (𝟙 (F.obj a))), G.map₂ (F.map₂ u))) ≫
      (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f')) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f')) from
        (G.map₂ (F.iotaApp a), G.map₂ (𝟙 (F.map₁ f')))) ≅
    (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f)) from
        (G.map₂ (F.iotaApp a), G.map₂ (𝟙 (F.map₁ f)))) ≫
      (show
        (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f')) from
        (G.map₂ (𝟙 (F.map₁ (𝟙 a))), G.map₂ (F.map₂ u))) :=
  (Pseudofunctor.prodMap
    (G.homPf (F.obj a) (F.obj a))
    (G.homPf (F.obj a) (F.obj b))).mapSquare
      ((gammaCoreEta F).naturality u)

@[simp] private lemma gammaCoreEtaMappedNat_fst (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreEtaMappedNat F G u).hom.1 =
      (G.mapSquare (TrihomData.slideIota (F.iotaApp a))).hom := by
  rfl

@[simp] private lemma gammaCoreEtaMappedNat_snd (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaCoreEtaMappedNat F G u).hom.2 =
      (G.mapSquare
        ((ρ_ (F.map₂ u)) ≪≫ (λ_ (F.map₂ u)).symm)).hom := by
  rfl

private def gammaCoreEtaProductSourceCompare (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f')) from
        (𝟙 (G.map₁ (𝟙 (F.obj a))), G.map₂ (F.map₂ u))) ≫
      (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f')) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f')) from
        (G.map₂ (F.iotaApp a), 𝟙 (G.map₁ (F.map₁ f')))) ≅
    (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f')) from
        (G.map₂ (𝟙 (𝟙 (F.obj a))), G.map₂ (F.map₂ u))) ≫
      (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f')) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f')) from
        (G.map₂ (F.iotaApp a), G.map₂ (𝟙 (F.map₁ f')))) :=
  Bicategory.twoFactorComparisonIso
    ((G.mapId₂ (𝟙 (F.obj a))).symm.prod
      (Iso.refl (G.map₂ (F.map₂ u))))
    ((Iso.refl (G.map₂ (F.iotaApp a))).prod
      (G.mapId₂ (F.map₁ f')).symm)

private def gammaCoreEtaProductTargetCompare (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f)) from
        (G.map₂ (F.iotaApp a), 𝟙 (G.map₁ (F.map₁ f)))) ≫
      (show
        (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f')) from
        (𝟙 (G.map₁ (F.map₁ (𝟙 a))), G.map₂ (F.map₂ u))) ≅
    (show
        (G.map₁ (𝟙 (F.obj a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f)) from
        (G.map₂ (F.iotaApp a), G.map₂ (𝟙 (F.map₁ f)))) ≫
      (show
        (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f)) ⟶
          (G.map₁ (F.map₁ (𝟙 a)), G.map₁ (F.map₁ f')) from
        (G.map₂ (𝟙 (F.map₁ (𝟙 a))), G.map₂ (F.map₂ u))) :=
  Bicategory.twoFactorComparisonIso
    ((Iso.refl (G.map₂ (F.iotaApp a))).prod
      (G.mapId₂ (F.map₁ f)).symm)
    ((G.mapId₂ (F.map₁ (𝟙 a))).symm.prod
      (Iso.refl (G.map₂ (F.map₂ u))))

set_option backward.isDefEq.respectTransparency false in
private lemma gammaCoreEta_product_source_face (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let nStd := Iso.prod
      (TrihomData.slideIota (G.map₂ (F.iotaApp a)))
      ((ρ_ (G.map₂ (F.map₂ u))) ≪≫ (λ_ (G.map₂ (F.map₂ u))).symm)
    nStd.hom ≫ (gammaCoreEtaProductTargetCompare F G u).hom =
      (gammaCoreEtaProductSourceCompare F G u).hom ≫
        (gammaCoreEtaMappedNat F G u).hom := by
  dsimp only
  apply Prod.ext
  · dsimp [gammaCoreEtaProductTargetCompare,
      gammaCoreEtaProductSourceCompare,
      Bicategory.twoFactorComparisonIso, TrihomData.slideIota]
    simp only [gammaCoreEtaMappedNat_fst]
    unfold TrihomData.slideIota
    unfold TrihomData.mapSquare
    simp only [Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂_comp,
      (G.homPf (F.obj a) (F.obj a)).map₂_left_unitor,
      (G.homPf (F.obj a) (F.obj a)).map₂_rightUnitor_inv,
      Category.assoc]
    simp
  · dsimp [gammaCoreEtaProductTargetCompare,
      gammaCoreEtaProductSourceCompare,
      Bicategory.twoFactorComparisonIso]
    simp only [gammaCoreEtaMappedNat_snd]
    unfold TrihomData.mapSquare
    simp only [Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂_comp,
      (G.homPf (F.obj a) (F.obj b)).map₂_right_unitor,
      (G.homPf (F.obj a) (F.obj b)).map₂_leftUnitor_inv,
      Category.assoc]
    simp

private lemma gammaCoreEtaRight_source_face (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (squareTensorRight
        (TrihomData.slideIota (G.map₂ (F.iotaApp a)))
        (G.map₂ (F.map₂ u))).hom ≫
      (Bicategory.twoFactorComparisonIso
        (gammaCoreSourceCompare F G f)
        (gammaCoreInnerBoundaryCompare F G u)).hom =
    (Bicategory.twoFactorComparisonIso
        (gammaCoreBoundaryCompare F G u)
        (gammaCoreSourceCompare F G f')).hom ≫
      (gammaCoreEtaRightNat F G u).hom := by
  let P := Pseudofunctor.prodMap
    (G.homPf (F.obj a) (F.obj a)) (G.homPf (F.obj a) (F.obj b))
  let H := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj a))
    (c := G.obj (F.obj b))
  let nStd := Iso.prod
    (TrihomData.slideIota (G.map₂ (F.iotaApp a)))
    ((ρ_ (G.map₂ (F.map₂ u))) ≪≫ (λ_ (G.map₂ (F.map₂ u))).symm)
  let nMapped := gammaCoreEtaMappedNat F G u
  let iX := (G.mapId₂ (𝟙 (F.obj a))).symm.prod
    (Iso.refl (G.map₂ (F.map₂ u)))
  let iA₁ := (Iso.refl (G.map₂ (F.iotaApp a))).prod
    (G.mapId₂ (F.map₁ f')).symm
  let iA₀ := (Iso.refl (G.map₂ (F.iotaApp a))).prod
    (G.mapId₂ (F.map₁ f)).symm
  let iY := (G.mapId₂ (F.map₁ (𝟙 a))).symm.prod
    (Iso.refl (G.map₂ (F.map₂ u)))
  have hProd := gammaCoreEta_product_source_face F G u
  dsimp only [gammaCoreEtaProductTargetCompare,
    gammaCoreEtaProductSourceCompare] at hProd
  set_option backward.isDefEq.respectTransparency false in
    have key := Pseudofunctor.mapSquare_fourCorner_congr H nStd nMapped
      iX iA₁ iA₀ iY hProd
  have hMapped₁ : HEq (H.mapSquare nMapped)
      (H.mapSquare (P.mapSquare ((gammaCoreEta F).naturality u))) := by
    rfl
  have hMapped₂ : HEq
      (H.mapSquare (P.mapSquare ((gammaCoreEta F).naturality u)))
      ((P.comp H).mapSquare ((gammaCoreEta F).naturality u)) :=
    heq_of_eq (P.mapSquare_comp H ((gammaCoreEta F).naturality u)).symm
  have hMapped₃ : HEq
      ((P.comp H).mapSquare ((gammaCoreEta F).naturality u))
      (gammaCoreEtaRightNat F G u) := by
    rfl
  have hMappedIso : (H.mapSquare nMapped) = gammaCoreEtaRightNat F G u :=
    eq_of_heq (hMapped₁.trans (hMapped₂.trans hMapped₃))
  have hMapped : (H.mapSquare nMapped).hom =
      (gammaCoreEtaRightNat F G u).hom := congrArg Iso.hom hMappedIso
  rw [← hMapped]
  exact key

private lemma gammaCoreNativeSrcNat_eq_raw (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    gammaCoreNativeSrcNat F G u = gammaCoreRawSrcNat F G u := by
  rfl

private lemma gammaCoreChiLeft_source_face_aux (F : TrihomCells S T) (G : TrihomCells T U) {a b :
  S} {f f' : a ⟶ b} (u : f ⟶ f') :
    ((gammaCoreInnerBoundaryCompare F G u).symm.hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
      (G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)).hom =
      ((gammaCoreChiLeft F G).naturality u).hom := by
  have h := gammaCoreChiLeft_source_face F G u
  have h1 : ((gammaCoreInnerBoundaryCompare F G u).symm.hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
        (G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)).hom =
      ((gammaCoreInnerBoundaryCompare F G u).symm.hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
        (((gammaCoreInnerBoundaryCompare F G u).hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
          ((gammaCoreChiLeft F G).naturality u).hom) :=
    congrArg (fun t => (gammaCoreInnerBoundaryCompare F G u).symm.hom ▷
      G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f') ≫ t) h.symm
  have h2 : ((gammaCoreInnerBoundaryCompare F G u).symm.hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
        (((gammaCoreInnerBoundaryCompare F G u).hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
          ((gammaCoreChiLeft F G).naturality u).hom) =
      ((((gammaCoreInnerBoundaryCompare F G u).symm.hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
          ((gammaCoreInnerBoundaryCompare F G u).hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f'))) ≫
        ((gammaCoreChiLeft F G).naturality u).hom) :=
    (Category.assoc _ _ _).symm
  have h3 : ((((gammaCoreInnerBoundaryCompare F G u).symm.hom ▷
    G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
          ((gammaCoreInnerBoundaryCompare F G u).hom ▷ G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f'))) ≫
        ((gammaCoreChiLeft F G).naturality u).hom) =
      ((((gammaCoreInnerBoundaryCompare F G u).symm.hom ≫
            (gammaCoreInnerBoundaryCompare F G u).hom) ▷
          G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
        ((gammaCoreChiLeft F G).naturality u).hom) :=
    congrArg (· ≫ ((gammaCoreChiLeft F G).naturality u).hom)
      (Bicategory.comp_whiskerRight _ _ _).symm
  have h4 : ((((gammaCoreInnerBoundaryCompare F G u).symm.hom ≫
            (gammaCoreInnerBoundaryCompare F G u).hom) ▷
          G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) ≫
        ((gammaCoreChiLeft F G).naturality u).hom) =
      ((gammaCoreChiLeft F G).naturality u).hom := by
    have hinv : (gammaCoreInnerBoundaryCompare F G u).symm.hom ≫
        (gammaCoreInnerBoundaryCompare F G u).hom = 𝟙 _ :=
      (gammaCoreInnerBoundaryCompare F G u).symm.hom_inv_id
    set_option backward.isDefEq.respectTransparency false in
      simp only [hinv, Bicategory.id_whiskerRight, Category.id_comp]
  rw [h1, h2, h3, h4]

private theorem twoFactorNaturalityIso_fourCorner_congr {B : Type uB} [Bicategory.{wB, vB} B]
    {o₀ o₁ o₂ o₃ o₄ o₅ : B}
    {X X₁ : o₀ ⟶ o₁} {A' C' : o₁ ⟶ o₃} {A C : o₀ ⟶ o₂} {Y Y₁ : o₂ ⟶ o₃}
    {B' : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄} {Z : o₄ ⟶ o₅}
    (k : X ≅ X₁) (i' : A' ≅ C') (i : A ≅ C) (j : Y ≅ Y₁)
    (nA : X ≫ A' ≅ A ≫ Y) (mA : X₁ ≫ C' ≅ C ≫ Y₁)
    (nB : Y ≫ B' ≅ B₀ ≫ Z) (mB : Y₁ ≫ B' ≅ B₀ ≫ Z)
    (hA : nA.hom ≫ (Bicategory.twoFactorComparisonIso i j).hom =
      (Bicategory.twoFactorComparisonIso k i').hom ≫ mA.hom)
    (hB : (j.symm.hom ▷ B') ≫ nB.hom = mB.hom) :
    (Bicategory.twoFactorNaturalityIso nA nB).hom ≫ ((Bicategory.whiskerRightIso i B₀).hom ▷ Z) =
      (X ◁ (Bicategory.whiskerRightIso i' B').hom) ≫
        (Bicategory.whiskerRightIso k (C' ≫ B')).hom ≫
          (Bicategory.twoFactorNaturalityIso mA mB).hom := by
  dsimp [Bicategory.twoFactorNaturalityIso, Bicategory.twoFactorComparisonIso] at hA ⊢
  simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Category.assoc] at hA ⊢
  have hJ : (C ◁ j.hom) ≫ (C ◁ j.symm.hom) = 𝟙 _ := by
    simp only [Iso.symm_hom, ← Bicategory.whiskerLeft_comp, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id]
  have hA'_eq : nA.hom ≫ (i.hom ▷ Y) =
      (k.hom ▷ A') ≫ (X₁ ◁ i'.hom) ≫ mA.hom ≫ (C ◁ j.symm.hom) := by
    calc
      nA.hom ≫ (i.hom ▷ Y)
        = nA.hom ≫ (i.hom ▷ Y) ≫ 𝟙 _ := by simp only [Category.comp_id]
      _ = nA.hom ≫ (i.hom ▷ Y) ≫ ((C ◁ j.hom) ≫ (C ◁ j.symm.hom)) := by rw [hJ]
      _ = (nA.hom ≫ (i.hom ▷ Y) ≫ (C ◁ j.hom)) ≫ (C ◁ j.symm.hom) := by
            simp only [Category.assoc]
      _ = ((k.hom ▷ A') ≫ (X₁ ◁ i'.hom) ≫ mA.hom) ≫ (C ◁ j.symm.hom) := by rw [hA]
      _ = (k.hom ▷ A') ≫ (X₁ ◁ i'.hom) ≫ mA.hom ≫ (C ◁ j.symm.hom) := by
            simp only [Category.assoc]
  calc
    (α_ X A' B').inv ≫ (nA.hom ▷ B') ≫ (α_ A Y B').hom ≫ (A ◁ nB.hom) ≫
        (α_ A B₀ Z).inv ≫ ((i.hom ▷ B₀) ▷ Z)
      = (α_ X A' B').inv ≫ (nA.hom ▷ B') ≫ (α_ A Y B').hom ≫ (A ◁ nB.hom) ≫
          (i.hom ▷ (B₀ ≫ Z)) ≫ (α_ C B₀ Z).inv := by
          have hα : (α_ A B₀ Z).inv ≫ ((i.hom ▷ B₀) ▷ Z) = (i.hom ▷ (B₀ ≫ Z)) ≫ (α_ C B₀ Z).inv :=
            by
            bicategory
          simp only [hα]
      _ = (α_ X A' B').inv ≫ (nA.hom ▷ B') ≫ (α_ A Y B').hom ≫
          (i.hom ▷ (Y ≫ B')) ≫ (C ◁ nB.hom) ≫ (α_ C B₀ Z).inv := by
        slice_lhs 4 5 => rw [Bicategory.whisker_exchange]
        simp only [Category.assoc]
      _ = (α_ X A' B').inv ≫ ((nA.hom ≫ (i.hom ▷ Y)) ▷ B') ≫ (α_ C Y B').hom ≫
          (C ◁ nB.hom) ≫ (α_ C B₀ Z).inv := by bicategory
      _ = (α_ X A' B').inv ≫
          (((k.hom ▷ A') ≫ (X₁ ◁ i'.hom) ≫ mA.hom ≫ (C ◁ j.symm.hom)) ▷ B') ≫
            (α_ C Y B').hom ≫ (C ◁ nB.hom) ≫ (α_ C B₀ Z).inv := by rw [hA'_eq]
      _ = (α_ X A' B').inv ≫ (k.hom ▷ A' ▷ B') ≫ ((X₁ ◁ i'.hom) ▷ B') ≫ (mA.hom ▷ B') ≫
          ((C ◁ j.symm.hom) ▷ B') ≫ (α_ C Y B').hom ≫ (C ◁ nB.hom) ≫ (α_ C B₀ Z).inv := by
          simp only [Bicategory.comp_whiskerRight, Category.assoc]
      _ = (α_ X A' B').inv ≫ (k.hom ▷ A' ▷ B') ≫ ((X₁ ◁ i'.hom) ▷ B') ≫ (mA.hom ▷ B') ≫
          (α_ C Y₁ B').hom ≫ (C ◁ (j.symm.hom ▷ B')) ≫ (C ◁ nB.hom) ≫ (α_ C B₀ Z).inv := by
          have hαJ : ((C ◁ j.symm.hom) ▷ B') ≫ (α_ C Y B').hom = (α_ C Y₁ B').hom ≫ (C ◁
            (j.symm.hom ▷ B')) := by
            simp
          slice_lhs 5 6 => rw [hαJ]
          simp only [Category.assoc]
      _ = (α_ X A' B').inv ≫ (k.hom ▷ A' ▷ B') ≫ ((X₁ ◁ i'.hom) ▷ B') ≫ (mA.hom ▷ B') ≫
          (α_ C Y₁ B').hom ≫ (C ◁ ((j.symm.hom ▷ B') ≫ nB.hom)) ≫ (α_ C B₀ Z).inv := by
        slice_lhs 6 7 => rw [← Bicategory.whiskerLeft_comp]
      _ = (α_ X A' B').inv ≫ (k.hom ▷ A' ▷ B') ≫ ((X₁ ◁ i'.hom) ▷ B') ≫ (mA.hom ▷ B') ≫
          (α_ C Y₁ B').hom ≫ (C ◁ mB.hom) ≫ (α_ C B₀ Z).inv := by rw [hB]
      _ = (X ◁ (i'.hom ▷ B')) ≫ (k.hom ▷ (C' ≫ B')) ≫ (α_ X₁ C' B').inv ≫ (mA.hom ▷ B') ≫
          (α_ C Y₁ B').hom ≫ (C ◁ mB.hom) ≫ (α_ C B₀ Z).inv := by
          have h1 : (α_ X A' B').inv ≫ (k.hom ▷ A' ▷ B') = (k.hom ▷ (A' ≫ B')) ≫
            (α_ X₁ A' B').inv := by
            bicategory
          have h2 : (α_ X₁ A' B').inv ≫ ((X₁ ◁ i'.hom) ▷ B') = (X₁ ◁ (i'.hom ▷ B')) ≫
            (α_ X₁ C' B').inv := by
            bicategory
          have h3 : (k.hom ▷ (A' ≫ B')) ≫ (X₁ ◁ (i'.hom ▷ B')) = (X ◁ (i'.hom ▷ B')) ≫ (k.hom ▷
            (C' ≫ B')) := by
            rw [Bicategory.whisker_exchange]
          have hPrefix : (α_ X A' B').inv ≫ (k.hom ▷ A' ▷ B') ≫ ((X₁ ◁ i'.hom) ▷ B') =
              (X ◁ (i'.hom ▷ B')) ≫ (k.hom ▷ (C' ≫ B')) ≫ (α_ X₁ C' B').inv := by
            calc
              (α_ X A' B').inv ≫ (k.hom ▷ A' ▷ B') ≫ ((X₁ ◁ i'.hom) ▷ B')
                = (k.hom ▷ (A' ≫ B')) ≫ (α_ X₁ A' B').inv ≫ ((X₁ ◁ i'.hom) ▷ B') := by
                  rw [← Category.assoc, h1, Category.assoc]
              _ = (k.hom ▷ (A' ≫ B')) ≫ (X₁ ◁ (i'.hom ▷ B')) ≫ (α_ X₁ C' B').inv := by
                  rw [h2]
              _ = (X ◁ (i'.hom ▷ B')) ≫ (k.hom ▷ (C' ≫ B')) ≫ (α_ X₁ C' B').inv := by
                  rw [← Category.assoc, h3, Category.assoc]
          slice_lhs 1 3 => rw [hPrefix]
          simp only [Category.assoc]
      _ = _ := by bicategory

private lemma gammaCoreStdSrcNat_eq_coreSrc (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    gammaCoreStdSrcNat F G u = gammaCoreSrcNat F G u := by
  apply Iso.ext
  have hA_w := gammaCoreEtaRight_source_face F G u
  have hB_w2 := gammaCoreChiLeft_source_face_aux F G u
  let bIso : (G.map₁ (F.map₁ (𝟙 a)) ◁ₜ G.map₂ (F.map₂ u)) ≅
      (G.map₂ (𝟙 (F.map₁ (𝟙 a))) ⊗ₜ G.map₂ (F.map₂ u)) :=
    gammaCoreInnerBoundaryCompare F G u
  let cIso : (G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f)) ≅
      (G.map₂ (F.iotaApp a) ⊗ₜ G.map₂ (𝟙 (F.map₁ f))) :=
    gammaCoreSourceCompare F G f
  let c'Iso : (G.map₂ (F.iotaApp a) ▷ₜ G.map₁ (F.map₁ f')) ≅
      (G.map₂ (F.iotaApp a) ⊗ₜ G.map₂ (𝟙 (F.map₁ f'))) :=
    gammaCoreSourceCompare F G f'
  let kIso : (G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ≅
      (G.map₂ (𝟙 (𝟙 (F.obj a))) ⊗ₜ G.map₂ (F.map₂ u)) :=
    gammaCoreBoundaryCompare F G u
  let etaNat := gammaCoreEtaRightNat F G u
  let chiLeftNatIso := (gammaCoreChiLeft F G).naturality u
  let nA := squareTensorRight (TrihomData.slideIota (G.map₂ (F.iotaApp a))) (G.map₂ (F.map₂ u))
  let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
  let mA := etaNat
  let mB := chiLeftNatIso
  have hFour := twoFactorNaturalityIso_fourCorner_congr kIso c'Iso cIso bIso nA mA nB mB hA_w hB_w2
  have hStd : gammaCoreStdSrcNat F G u = Bicategory.twoFactorNaturalityIso nA nB := by rfl
  have hNative : gammaCoreNativeSrcNat F G u = Bicategory.twoFactorNaturalityIso mA mB := by rfl
  have hRawNative : gammaCoreRawSrcNat F G u = gammaCoreNativeSrcNat F G u :=
    (gammaCoreNativeSrcNat_eq_raw F G u).symm
  have hPasting_f : gammaCorePastingCompare F G f =
      Bicategory.whiskerRightIso cIso (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)) := by rfl
  have hPasting_f' : gammaCorePastingCompare F G f' =
      Bicategory.whiskerRightIso c'Iso (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')) := by rfl
  let m := ((gammaCorePastingCompare F G f).hom ▷ G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u))
  set_option backward.isDefEq.respectTransparency false in
  have hFourAligned :
      (Bicategory.twoFactorNaturalityIso nA nB).hom ≫
        ((Bicategory.whiskerRightIso cIso (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f))).hom ▷
          G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)) =
      ((G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
        (Bicategory.whiskerRightIso c'Iso (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f'))).hom) ≫
        (Bicategory.whiskerRightIso kIso (gammaCoreRawSrc F G f')).hom ≫
          (Bicategory.twoFactorNaturalityIso mA mB).hom := by
    simpa only [gammaCoreRawSrc] using hFour
  set_option backward.isDefEq.respectTransparency false in
  have hThrough : (gammaCoreStdSrcNat F G u).hom ≫ m =
      ((G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
        (Bicategory.whiskerRightIso c'Iso (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f'))).hom) ≫
        (Bicategory.whiskerRightIso kIso (gammaCoreRawSrc F G f')).hom ≫
          (Bicategory.twoFactorNaturalityIso mA mB).hom := by
    calc (gammaCoreStdSrcNat F G u).hom ≫ m
        = (Bicategory.twoFactorNaturalityIso nA nB).hom ≫
            ((Bicategory.whiskerRightIso cIso (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f))).hom ▷
              G.map₂ (F.map₁ (𝟙 a) ◁ₜ F.map₂ u)) := by
          dsimp only [m]
          rw [hStd, hPasting_f]
      _ = ((G.map₁ (𝟙 (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
            (Bicategory.whiskerRightIso c'Iso (G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f'))).hom) ≫
            (Bicategory.whiskerRightIso kIso (gammaCoreRawSrc F G f')).hom ≫
              (Bicategory.twoFactorNaturalityIso mA mB).hom := hFourAligned
  rw [← cancel_mono m]
  rw [gammaCorePastingCompare_naturality F G u]
  set_option backward.isDefEq.respectTransparency false in
    rw [hThrough]
  dsimp [gammaCoreSrcNat, gammaCoreMidSrcNat, m]
  rw [hRawNative, hPasting_f', hNative]
  simp only [Iso.trans_hom, Bicategory.twoFactorComparisonIso,
    Iso.refl_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeft_id,
    Category.comp_id]
  bicategory


/-- Second stage of `compGamma`: whisker `G` applied to `F.gamma f` by the prefix. -/
private def gammaMapF (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) : gammaBeforeF F G f ≅ gammaAfterF F G f :=
  whiskerLeftIso (gammaPrefix F G f) (G.map₃Iso (F.gamma f))

private lemma gammaMapF_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaBeforeFNat F G u).hom ≫
        ((gammaMapF F G f).hom ▷ G.map₂ (F.map₂ u)) =
      ((𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (gammaMapF F G f').hom) ≫
        (gammaAfterFNat F G u).hom := by
  have hA :
      (gammaPrefixNat F G u).hom ≫
          ((Iso.refl (gammaPrefix F G f)).hom ▷
            G.map₂ (𝟙 (F.obj a) ◁ₜ F.map₂ u)) =
        ((𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (Iso.refl (gammaPrefix F G f')).hom) ≫
            (gammaPrefixNat F G u).hom := by
    simp only [Iso.refl_hom, Bicategory.id_whiskerRight,
      Bicategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
  have h := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl (gammaPrefix F G f))
    (Iso.refl (gammaPrefix F G f'))
    (G.map₃Iso (F.gamma f)) (G.map₃Iso (F.gamma f'))
    (gammaPrefixNat F G u) (gammaPrefixNat F G u)
    (G.mapSquare (TrihomData.gammaSrcNatIso F.toTrihomData u))
    (G.mapSquare (gammaTgtNatIso F u)) hA
    (mapSquare_gamma_naturality F G u)
  dsimp only [gammaBeforeFNat, gammaAfterFNat, gammaBeforeF, gammaAfterF]
  simpa only [gammaMapF, Bicategory.twoFactorComparisonIso,
    Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.id_whiskerRight,
    Category.id_comp] using h

/-- Third stage of `compGamma`: reassociate `gammaAfterF` so that `G`'s own
left-unit source pasting at `F.map₁ f` appears. -/
private def gammaAssoc (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    gammaAfterF F G f ≅ G.gammaSrc (F.map₁ f) :=
  α_ _ _ _

private lemma gammaAssoc_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaAfterFNat F G u).hom ≫
        ((gammaAssoc F G f).hom ▷ G.map₂ (F.map₂ u)) =
      ((𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (gammaAssoc F G f').hom) ≫
        G.gammaSrcNat (F.map₂ u) := by
  dsimp only [gammaAfterFNat, gammaPrefixNat, gammaTgtNatIso,
    gammaAfterF, gammaPrefix, gammaAssoc, TrihomData.gammaSrcNat,
    TrihomData.gammaTgt, TrihomData.gammaSrc,
    Bicategory.twoFactorNaturalityIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    bicategoricalComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso,
    BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.left_iso,
    BicategoricalCoherence.left'_iso, BicategoricalCoherence.right_iso,
    BicategoricalCoherence.right'_iso, Iso.refl_hom,
    Category.id_comp, Category.comp_id, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight,
    Bicategory.comp_whiskerRight,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

/-- Fourth stage of `compGamma`: reassociate, then apply `G.gamma`. -/
private def gammaMapG (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    gammaAfterF F G f ≅ G.gammaTgt (F.map₁ f) :=
  gammaAssoc F G f ≪≫ G.gamma (F.map₁ f)

private lemma gammaMapG_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (gammaAfterFNat F G u).hom ≫
        ((gammaMapG F G f).hom ▷ G.map₂ (F.map₂ u)) =
      ((𝟙 (G.obj (F.obj a)) ◁ₜ G.map₂ (F.map₂ u)) ◁
          (gammaMapG F G f').hom) ≫
        G.gammaTgtNat (F.map₂ u) := by
  dsimp only [gammaMapG]
  simp only [Iso.trans_hom, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc, gammaAssoc_naturality F G u]
  simp only [Category.assoc]
  rw [← G.gamma_naturality (F.map₂ u)]

/-- First-stage factorization: naturality of the leading `whiskerRightComp`
step in `compGammaExpandRaw`. Specializes
`whiskerRightComp_squareTensorRight_naturality` to the concrete
`ι^G ≫ G.map₂(ι^F)` boundary, isolating the split
`(ι^G ≫ G.map₂(ι^F)) ▷ G.map₁(F.map₁ f)` ≅
`(ι^G ▷ G.map₁(F.map₁ f)) ≫ (G.map₂(ι^F) ▷ G.map₁(F.map₁ f))`
and its immediately adjacent `squareTensorRight` naturality. This comparison
enters the proof of `gammaExpand_naturality`; the `α_`-reassociation is handled by
`threeFactorReassocNaturality` when composing with the tail. -/
private lemma gammaExpand_leadingWhiskerRight_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    (squareTensorRight (TrihomData.slideIota (p ≫ q)) w).hom ≫
      ((whiskerRightComp p q h).hom ▷ (𝟙 _ ⊗ₜ w)) =
    ((𝟙 _ ⊗ₜ w) ◁ (whiskerRightComp p q h').hom) ≫
      (Bicategory.twoFactorNaturalityIso
        (squareTensorRight (TrihomData.slideIota p) w)
        (squareTensorRight (TrihomData.slideIota q) w)).hom := by
  exact TricategoryStruct.whiskerRightComp_squareTensorRight_naturality _ _ _

/-- Tail naturality for `gammaExpand`: the 3-factor boundary
    `(χ^G ≫ G(F.χ) ≫ G(F.lUnit₂))` slides past `G(F.map₂ u)` via
    `chiNatWhiskerLeft` and `mapSquare` naturalities. -/
private def gammaExpandTailNat (F : TrihomCells S T) (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b}
    (u : f ⟶ f') :
    (G.map₁ (F.map₁ (𝟙 a)) ◁ₜ G.map₂ (F.map₂ u)) ≫
        (((G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f') ≫ G.map₂ (F.chiApp (𝟙 a) f')) ≫
          G.map₂ (F.map₂ (lUnit₂ f')))) ≅
      (((G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f) ≫ G.map₂ (F.chiApp (𝟙 a) f)) ≫
          G.map₂ (F.map₂ (lUnit₂ f)))) ≫ G.map₂ (F.map₂ u) :=
  Bicategory.twoFactorNaturalityIso (Bicategory.twoFactorNaturalityIso (G.chiNatWhiskerLeft (F.map₁
    (𝟙 a)) (F.map₂ u)) (G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u))) (G.mapSquare (F.mapSquare
      (lUnitNat u)))

private lemma gammaExpand_stage1_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
    let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let C' := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let D' := G.map₂ (F.map₂ (lUnit₂ f'))
    let Tail := (B ≫ C) ≫ D
    let Tail' := (B' ≫ C') ≫ D'
    let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
    let nP := squareTensorRight (TrihomData.slideIota p) w
    let nQ := squareTensorRight (TrihomData.slideIota q) w
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫
      ((Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail).hom ▷ w) =
      (X0 ◁ (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail').hom) ≫
      (Bicategory.twoFactorNaturalityIso (Bicategory.twoFactorNaturalityIso nP nQ) nTail).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := (B ≫ C) ≫ D
  let Tail' := (B' ≫ C') ≫ D'
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  have hLead := gammaExpand_leadingWhiskerRight_naturality F G u
  have hTail : nTail.hom ≫ (Iso.refl Tail).hom ▷ w =
      ((G.map₁ (F.map₁ (𝟙 a)) ◁ₜ w) ◁ (Iso.refl Tail').hom) ≫ nTail.hom := by
    simpa only [Iso.refl_hom, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp] using (Category.comp_id nTail.hom)
  have hCong := Bicategory.twoFactorNaturalityIso_congr
    (whiskerRightComp p q h) (whiskerRightComp p q h')
    (Iso.refl Tail) (Iso.refl Tail')
    nPQ (Bicategory.twoFactorNaturalityIso nP nQ) nTail nTail
    hLead hTail
  have hCompL : (Bicategory.twoFactorComparisonIso (whiskerRightComp p q h) (Iso.refl Tail)).hom =
      (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail).hom := by
    simp [Bicategory.twoFactorComparisonIso]
  have hCompR : (Bicategory.twoFactorComparisonIso (whiskerRightComp p q h') (Iso.refl Tail')).hom =
      (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail').hom := by
    simp [Bicategory.twoFactorComparisonIso]
  simp only [hCompL, hCompR] at hCong
  exact hCong

private lemma gammaExpand_assoc_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
    let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let C' := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let D' := G.map₂ (F.map₂ (lUnit₂ f'))
    let Tail := (B ≫ C) ≫ D
    let Tail' := (B' ≫ C') ≫ D'
    let A := p ▷ₜ h
    let A' := p ▷ₜ h'
    let A1 := q ▷ₜ h
    let A1' := q ▷ₜ h'
    let nP := squareTensorRight (TrihomData.slideIota p) w
    let nQ := squareTensorRight (TrihomData.slideIota q) w
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    (Bicategory.twoFactorNaturalityIso (Bicategory.twoFactorNaturalityIso nP nQ) nTail).hom ≫
      ((α_ A A1 Tail).hom ▷ w) =
      (X0 ◁ (α_ A' A1' Tail').hom) ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso nQ nTail)).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := (B ≫ C) ≫ D
  let Tail' := (B' ≫ C') ≫ D'
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let A1 := q ▷ₜ h
  let A1' := q ▷ₜ h'
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  exact Bicategory.threeFactorReassocNaturality nP nQ nTail

private lemma gammaExpand_firstTwo_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
    let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let C' := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let D' := G.map₂ (F.map₂ (lUnit₂ f'))
    let Tail := (B ≫ C) ≫ D
    let Tail' := (B' ≫ C') ≫ D'
    let A := p ▷ₜ h
    let A' := p ▷ₜ h'
    let A1 := q ▷ₜ h
    let A1' := q ▷ₜ h'
    let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
    let nP := squareTensorRight (TrihomData.slideIota p) w
    let nQ := squareTensorRight (TrihomData.slideIota q) w
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
    let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ (I.hom ▷ w) =
      (X0 ◁ I'.hom) ≫
        (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso nQ nTail)).hom :=
          by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := (B ≫ C) ≫ D
  let Tail' := (B' ≫ C') ≫ D'
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let A1 := q ▷ₜ h
  let A1' := q ▷ₜ h'
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
  let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
  have hStage1 := gammaExpand_stage1_naturality F G u
  have hStage2 := gammaExpand_assoc_naturality F G u
  calc
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ (I.hom ▷ w)
        = (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫
          (((Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail).hom ≫ (α_ A A1 Tail).hom) ▷
            w) := by
          simp only [I, Iso.trans_hom]
    _ = (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫
          ((Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail).hom ▷ w ≫
            (α_ A A1 Tail).hom ▷ w) := by
          simp only [Bicategory.comp_whiskerRight]
    _ = (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫
          (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail).hom ▷ w ≫
          (α_ A A1 Tail).hom ▷ w := by
          rw [← Category.assoc]
    _ = _ := by
          rw [← Category.assoc, hStage1]
    _ = _ := by
          rw [Category.assoc, hStage2]
    _ = _ := by
          rw [← Category.assoc]
    _ = _ := by
          rw [← Bicategory.whiskerLeft_comp]
    _ = (X0 ◁ I'.hom) ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso nQ nTail)).hom := by
          dsimp only [X0, I', nP, nQ, nTail, A', A1', Tail',
            p, q, h', w, B', C', D']
          rfl

private lemma gammaExpand_third_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
    let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let C' := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let D' := G.map₂ (F.map₂ (lUnit₂ f'))
    let A := p ▷ₜ h
    let A' := p ▷ₜ h'
    let A1 := q ▷ₜ h
    let A1' := q ▷ₜ h'
    let nP := squareTensorRight (TrihomData.slideIota p) w
    let nQ := squareTensorRight (TrihomData.slideIota q) w
    let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
    let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
    let nD := G.mapSquare (F.mapSquare (lUnitNat u))
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
    let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
    let Jouter := Bicategory.whiskerLeftIso A J
    let Jouter' := Bicategory.whiskerLeftIso A' J'
    (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso nQ nTail)).hom ≫
      (Jouter.hom ▷ w) =
      (X0 ◁ Jouter'.hom) ≫
        (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
          (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom
            := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let A1 := q ▷ₜ h
  let A1' := q ▷ₜ h'
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
  let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
  let nD := G.mapSquare (F.mapSquare (lUnitNat u))
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
  let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
  let Jouter := Bicategory.whiskerLeftIso A J
  let Jouter' := Bicategory.whiskerLeftIso A' J'
  have hFour := fourFactorReassocNaturality nQ nB nC nD
  have hOuter : nP.hom ≫ (Iso.refl A).hom ▷ (𝟙 (G.map₁ (𝟙 (F.obj a))) ⊗ₜ w) =
      (X0 ◁ (Iso.refl A').hom) ≫ nP.hom := by
    simpa only [Iso.refl_hom, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp] using (Category.comp_id nP.hom)
  have hCompL : (Bicategory.twoFactorComparisonIso (Iso.refl A) J).hom =
      (Bicategory.whiskerLeftIso A J).hom := by
    simp [Bicategory.twoFactorComparisonIso]
  have hCompR : (Bicategory.twoFactorComparisonIso (Iso.refl A') J').hom =
      (Bicategory.whiskerLeftIso A' J').hom := by
    simp [Bicategory.twoFactorComparisonIso]
  have hCong := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl A) (Iso.refl A') J J' nP nP
    (Bicategory.twoFactorNaturalityIso nQ (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso nB nC) nD))
    (Bicategory.twoFactorNaturalityIso (Bicategory.twoFactorNaturalityIso nQ nB)
      (Bicategory.twoFactorNaturalityIso nC nD))
    hOuter hFour
  simp only [hCompL, hCompR] at hCong
  dsimp only [nTail, gammaExpandTailNat] at hCong ⊢
  exact hCong

private lemma gammaExpand_firstThree_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
    let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let C' := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let D' := G.map₂ (F.map₂ (lUnit₂ f'))
    let Tail := (B ≫ C) ≫ D
    let Tail' := (B' ≫ C') ≫ D'
    let A := p ▷ₜ h
    let A' := p ▷ₜ h'
    let A1 := q ▷ₜ h
    let A1' := q ▷ₜ h'
    let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
    let nP := squareTensorRight (TrihomData.slideIota p) w
    let nQ := squareTensorRight (TrihomData.slideIota q) w
    let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
    let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
    let nD := G.mapSquare (F.mapSquare (lUnitNat u))
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
    let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
    let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
    let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
    let Jouter := Bicategory.whiskerLeftIso A J
    let Jouter' := Bicategory.whiskerLeftIso A' J'
    let K := I ≪≫ Jouter
    let K' := I' ≪≫ Jouter'
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ (K.hom ▷ w) =
      (X0 ◁ K'.hom) ≫
        (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
          (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom
            := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := (B ≫ C) ≫ D
  let Tail' := (B' ≫ C') ≫ D'
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let A1 := q ▷ₜ h
  let A1' := q ▷ₜ h'
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
  let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
  let nD := G.mapSquare (F.mapSquare (lUnitNat u))
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
  let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
  let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
  let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
  let Jouter := Bicategory.whiskerLeftIso A J
  let Jouter' := Bicategory.whiskerLeftIso A' J'
  let K := I ≪≫ Jouter
  let K' := I' ≪≫ Jouter'
  have hFirstTwo := gammaExpand_firstTwo_naturality F G u
  have hThird := gammaExpand_third_naturality F G u
  calc
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ (K.hom ▷ w)
        = (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ ((I.hom ≫ Jouter.hom) ▷ w) := by
          simp only [K, Iso.trans_hom]
    _ = (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ (I.hom ▷ w ≫ Jouter.hom ▷ w) := by
          simp only [Bicategory.comp_whiskerRight]
    _ = (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ I.hom ▷ w ≫ Jouter.hom ▷ w := by
          rw [← Category.assoc]
    _ = (X0 ◁ I'.hom ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso nQ nTail)).hom) ≫
        Jouter.hom ▷ w := by
          rw [← Category.assoc, hFirstTwo]
    _ = X0 ◁ I'.hom ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso nQ nTail)).hom ≫
        Jouter.hom ▷ w := by
          rw [Category.assoc]
    _ = X0 ◁ I'.hom ≫
      ((Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso nQ nTail)).hom ≫
        Jouter.hom ▷ w) := by
          rw [← Category.assoc]
    _ = X0 ◁ I'.hom ≫ (X0 ◁ Jouter'.hom ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom)
          := by
          rw [hThird]
    _ = X0 ◁ I'.hom ≫ X0 ◁ Jouter'.hom ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom
          := by
          rfl
    _ = (X0 ◁ I'.hom ≫ X0 ◁ Jouter'.hom) ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom
          := by
          rw [← Category.assoc]
    _ = (X0 ◁ (I'.hom ≫ Jouter'.hom)) ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom
          := by
          rw [← Bicategory.whiskerLeft_comp]
    _ = (X0 ◁ K'.hom) ≫
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom
          := by
          dsimp only [K', X0, I', Jouter', A', A1', Tail', p, q, h', w, B', C', D', nP, nQ, nB, nC,
            nD]
          rfl

private lemma gammaExpand_fourth_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let nP := squareTensorRight (TrihomData.slideIota p) w
    let nQ := squareTensorRight (TrihomData.slideIota q) w
    let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
    let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
    let nD := G.mapSquare (F.mapSquare (lUnitNat u))
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    let L := gammaCoreContext F G f
    let L' := gammaCoreContext F G f'
    (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso nQ nB) (Bicategory.twoFactorNaturalityIso nC nD))).hom ≫
        (L.hom ▷ w) =
      (X0 ◁ L'.hom) ≫ (gammaCoreContextTgtNat F G u).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
  let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
  let nD := G.mapSquare (F.mapSquare (lUnitNat u))
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let L := gammaCoreContext F G f
  let L' := gammaCoreContext F G f'
  have hStdHEq : HEq (gammaCoreStdSrcNat F G u) (Bicategory.twoFactorNaturalityIso nQ nB) := HEq.rfl
  have hTailHEq : HEq (gammaCoreTailNat F G u) (Bicategory.twoFactorNaturalityIso nC nD) := HEq.rfl
  have hOuterHEq : HEq (gammaCoreOuterNat F G u) nP := HEq.rfl
  have hSrcHEq : HEq (gammaCoreContextSrcNat F G u)
      (Bicategory.twoFactorNaturalityIso nP
        (Bicategory.twoFactorNaturalityIso (Bicategory.twoFactorNaturalityIso nQ nB)
          (Bicategory.twoFactorNaturalityIso nC nD))) := by
    dsimp only [gammaCoreContextSrcNat]
    rw! (castMode := .all) [← gammaCoreStdSrcNat_eq_coreSrc F G u]
    rw! (castMode := .all) [hStdHEq, hTailHEq, hOuterHEq]
    exact HEq.rfl
  have hNat := gammaCoreContext_naturality F G u
  rw! (castMode := .all) (castTransparency := .all) [hSrcHEq] at hNat
  exact hNat

private lemma gammaExpand_fifthSixth_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
    let B0' := G.chiApp (𝟙 (F.obj a)) (F.map₁ f')
    let P := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)
    let P' := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let CPrime := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let DPrime := G.map₂ (F.map₂ (lUnit₂ f'))
    let Tail := C ≫ D
    let TailPrime := CPrime ≫ DPrime
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let A := p ▷ₜ h
    let A' := p ▷ₜ h'
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let _nP := squareTensorRight (TrihomData.slideIota p) w
    let _nB0 := G.chiNatWhiskerLeft (𝟙 (F.obj a)) (F.map₂ u)
    let _nPinner := G.mapSquare (squareTensorRight (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u))
    let _nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
    let _nD := G.mapSquare (F.mapSquare (lUnitNat u))
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    let M := Bicategory.whiskerLeftIso A (α_ B0 P Tail) ≪≫ (α_ A B0 (P ≫ Tail)).symm
    let M' := Bicategory.whiskerLeftIso A' (α_ B0' P' TailPrime) ≪≫ (α_ A' B0' (P' ≫
      TailPrime)).symm
    (gammaCoreContextTgtNat F G u).hom ≫ (M.hom ▷ w) =
      (X0 ◁ M'.hom) ≫ (gammaMappedBeforeFNat F G u).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
  let B0' := G.chiApp (𝟙 (F.obj a)) (F.map₁ f')
  let P := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)
  let P' := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let CPrime := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let DPrime := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := C ≫ D
  let TailPrime := CPrime ≫ DPrime
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nB0 := G.chiNatWhiskerLeft (𝟙 (F.obj a)) (F.map₂ u)
  let nPinner := G.mapSquare (squareTensorRight (TrihomData.slideIota (F.iotaApp a)) (F.map₂ u))
  let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
  let nD := G.mapSquare (F.mapSquare (lUnitNat u))
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let M := Bicategory.whiskerLeftIso A (α_ B0 P Tail) ≪≫ (α_ A B0 (P ≫ Tail)).symm
  let M' := Bicategory.whiskerLeftIso A' (α_ B0' P' TailPrime) ≪≫ (α_ A' B0' (P' ≫ TailPrime)).symm
  have hStdTgtHEq :
    HEq (gammaCoreStdTgtNat F G u) (Bicategory.twoFactorNaturalityIso nB0 nPinner) := HEq.rfl
  have hTailHEq : HEq (gammaCoreTailNat F G u) (Bicategory.twoFactorNaturalityIso nC nD) := HEq.rfl
  have hOuterHEq : HEq (gammaCoreOuterNat F G u) nP := HEq.rfl
  have hPrefixHEq : HEq (gammaPrefixNat F G u) (Bicategory.twoFactorNaturalityIso nP nB0) := HEq.rfl
  have hMapSrcHEq :
    HEq (gammaMappedSrcNat F G u) (Bicategory.twoFactorNaturalityIso nPinner
      (Bicategory.twoFactorNaturalityIso nC nD)) := HEq.rfl
  have hSrcHEq : HEq
      (Bicategory.twoFactorNaturalityIso nP (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso nB0 nPinner) (Bicategory.twoFactorNaturalityIso nC nD)))
      (gammaCoreContextTgtNat F G u) := by
    dsimp only [gammaCoreContextTgtNat]
    rw! (castMode := .all) [hStdTgtHEq, hTailHEq, hOuterHEq]
    exact HEq.rfl
  have hTgtHEq : HEq
      (Bicategory.twoFactorNaturalityIso (Bicategory.twoFactorNaturalityIso nP nB0)
        (Bicategory.twoFactorNaturalityIso nPinner (Bicategory.twoFactorNaturalityIso nC nD)))
      (gammaMappedBeforeFNat F G u) := by
    dsimp only [gammaMappedBeforeFNat]
    rw! (castMode := .all) [hPrefixHEq, hMapSrcHEq]
    exact HEq.rfl
  have hFour := fourFactorReassocNaturality nP nB0 nPinner (Bicategory.twoFactorNaturalityIso nC nD)
  rw! (castMode := .all) (castTransparency := .all) [hSrcHEq] at hFour
  rw! (castMode := .all) (castTransparency := .all) [hTgtHEq] at hFour
  exact hFour

private lemma gammaExpand_firstSix_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
    let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let C' := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let D' := G.map₂ (F.map₂ (lUnit₂ f'))
    let Tail := (B ≫ C) ≫ D
    let Tail' := (B' ≫ C' ) ≫ D'
    let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
    let B0' := G.chiApp (𝟙 (F.obj a)) (F.map₁ f')
    let P := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)
    let P' := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')
    let TailCore := gammaCoreTail F G f
    let TailCore' := gammaCoreTail F G f'
    let A := p ▷ₜ h
    let A' := p ▷ₜ h'
    let A1 := q ▷ₜ h
    let A1' := q ▷ₜ h'
    let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
    let _nP := squareTensorRight (TrihomData.slideIota p) w
    let _nQ := squareTensorRight (TrihomData.slideIota q) w
    let _nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
    let _nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
    let _nD := G.mapSquare (F.mapSquare (lUnitNat u))
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
    let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
    let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
    let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
    let Jouter := Bicategory.whiskerLeftIso A J
    let Jouter' := Bicategory.whiskerLeftIso A' J'
    let K := I ≪≫ Jouter
    let K' := I' ≪≫ Jouter'
    let L := gammaCoreContext F G f
    let L' := gammaCoreContext F G f'
    let M := Bicategory.whiskerLeftIso A (α_ B0 P TailCore) ≪≫ (α_ A B0 (P ≫ TailCore)).symm
    let M' := Bicategory.whiskerLeftIso A' (α_ B0' P' TailCore') ≪≫ (α_ A' B0' (P' ≫
      TailCore')).symm
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ (((K.hom ≫ L.hom) ≫ M.hom) ▷ w) =
      (X0 ◁ ((K'.hom ≫ L'.hom) ≫ M'.hom)) ≫ (gammaMappedBeforeFNat F G u).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := (B ≫ C) ≫ D
  let Tail' := (B' ≫ C' ) ≫ D'
  let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
  let B0' := G.chiApp (𝟙 (F.obj a)) (F.map₁ f')
  let P := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)
  let P' := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')
  let TailCore := gammaCoreTail F G f
  let TailCore' := gammaCoreTail F G f'
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let A1 := q ▷ₜ h
  let A1' := q ▷ₜ h'
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
  let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
  let nD := G.mapSquare (F.mapSquare (lUnitNat u))
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
  let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
  let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
  let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
  let Jouter := Bicategory.whiskerLeftIso A J
  let Jouter' := Bicategory.whiskerLeftIso A' J'
  let K := I ≪≫ Jouter
  let K' := I' ≪≫ Jouter'
  let L := gammaCoreContext F G f
  let L' := gammaCoreContext F G f'
  let M := Bicategory.whiskerLeftIso A (α_ B0 P TailCore) ≪≫ (α_ A B0 (P ≫ TailCore)).symm
  let M' := Bicategory.whiskerLeftIso A' (α_ B0' P' TailCore') ≪≫ (α_ A' B0' (P' ≫ TailCore')).symm
  have h1 := gammaExpand_firstThree_naturality F G u
  have h2 := gammaExpand_fourth_naturality F G u
  have h3 := gammaExpand_fifthSixth_naturality F G u
  exact Bicategory.threeStepNaturality
    (nA := (Bicategory.twoFactorNaturalityIso nPQ nTail).hom)
    (nB :=
      (Bicategory.twoFactorNaturalityIso nP
        (Bicategory.twoFactorNaturalityIso
          (Bicategory.twoFactorNaturalityIso nQ nB)
          (Bicategory.twoFactorNaturalityIso nC nD))).hom)
    (nC := (gammaCoreContextTgtNat F G u).hom)
    (nD := (gammaMappedBeforeFNat F G u).hom)
    (i₀ := K.hom) (i₁ := K'.hom)
    (j₀ := L.hom) (j₁ := L'.hom)
    (k₀ := M.hom) (k₁ := M'.hom)
    h1 h2 h3

private lemma gammaExpand_staged_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
    let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
    let C := G.map₂ (F.chiApp (𝟙 a) f)
    let C' := G.map₂ (F.chiApp (𝟙 a) f')
    let D := G.map₂ (F.map₂ (lUnit₂ f))
    let D' := G.map₂ (F.map₂ (lUnit₂ f'))
    let Tail := (B ≫ C) ≫ D
    let Tail' := (B' ≫ C') ≫ D'
    let TailCore := gammaCoreTail F G f
    let TailCore' := gammaCoreTail F G f'
    let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
    let B0' := G.chiApp (𝟙 (F.obj a)) (F.map₁ f')
    let P := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)
    let P' := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')
    let A := p ▷ₜ h
    let A' := p ▷ₜ h'
    let A1 := q ▷ₜ h
    let A1' := q ▷ₜ h'
    let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
    let _nP := squareTensorRight (TrihomData.slideIota p) w
    let _nQ := squareTensorRight (TrihomData.slideIota q) w
    let _nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
    let _nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
    let _nD := G.mapSquare (F.mapSquare (lUnitNat u))
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
    let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
    let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
    let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
    let Jouter := Bicategory.whiskerLeftIso A J
    let Jouter' := Bicategory.whiskerLeftIso A' J'
    let K := I ≪≫ Jouter
    let K' := I' ≪≫ Jouter'
    let L := gammaCoreContext F G f
    let L' := gammaCoreContext F G f'
    let M := Bicategory.whiskerLeftIso A (α_ B0 P TailCore) ≪≫ (α_ A B0 (P ≫ TailCore)).symm
    let M' := Bicategory.whiskerLeftIso A' (α_ B0' P' TailCore') ≪≫ (α_ A' B0' (P' ≫
      TailCore')).symm
    let C_ := gammaCollapse F G f
    let C_' := gammaCollapse F G f'
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ ((((K.hom ≫ L.hom) ≫ M.hom) ≫ C_.hom) ▷ w) =
      (X0 ◁ (((K'.hom ≫ L'.hom) ≫ M'.hom) ≫ C_'.hom)) ≫ (gammaBeforeFNat F G u).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := (B ≫ C) ≫ D
  let Tail' := (B' ≫ C') ≫ D'
  let TailCore := gammaCoreTail F G f
  let TailCore' := gammaCoreTail F G f'
  let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
  let B0' := G.chiApp (𝟙 (F.obj a)) (F.map₁ f')
  let P := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)
  let P' := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let A1 := q ▷ₜ h
  let A1' := q ▷ₜ h'
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nP := squareTensorRight (TrihomData.slideIota p) w
  let nQ := squareTensorRight (TrihomData.slideIota q) w
  let nB := G.chiNatWhiskerLeft (F.map₁ (𝟙 a)) (F.map₂ u)
  let nC := G.mapSquare (F.chiNatWhiskerLeft (𝟙 a) u)
  let nD := G.mapSquare (F.mapSquare (lUnitNat u))
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
  let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
  let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
  let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
  let Jouter := Bicategory.whiskerLeftIso A J
  let Jouter' := Bicategory.whiskerLeftIso A' J'
  let K := I ≪≫ Jouter
  let K' := I' ≪≫ Jouter'
  let L := gammaCoreContext F G f
  let L' := gammaCoreContext F G f'
  let M := Bicategory.whiskerLeftIso A (α_ B0 P TailCore) ≪≫ (α_ A B0 (P ≫ TailCore)).symm
  let M' := Bicategory.whiskerLeftIso A' (α_ B0' P' TailCore') ≪≫ (α_ A' B0' (P' ≫ TailCore')).symm
  let C_ := gammaCollapse F G f
  let C_' := gammaCollapse F G f'
  exact Bicategory.twoStepNaturality
    (nA := (Bicategory.twoFactorNaturalityIso nPQ nTail).hom)
    (nB := (gammaMappedBeforeFNat F G u).hom)
    (nC := (gammaBeforeFNat F G u).hom)
    (i₀ := ((K.hom ≫ L.hom) ≫ M.hom))
    (i₁ := ((K'.hom ≫ L'.hom) ≫ M'.hom))
    (j₀ := C_.hom)
    (j₁ := C_'.hom)
    (gammaExpand_firstSix_naturality F G u)
    (gammaCollapse_naturality F G u)

private def gammaExpandRaw (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :=
  compGammaExpandRaw F G f

private def gammaExpand (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrc f ≅
      gammaBeforeF F G f :=
  compGammaExpand F G f

private lemma gammaExpandRaw_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let _h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
    let _h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
    let nTail := gammaExpandTailNat F G u
    let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
    (Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ (gammaExpandRaw F G f).hom ▷ w =
      (X0 ◁ (gammaExpandRaw F G f').hom) ≫ (gammaBeforeFNat F G u).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let h := G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
  let h' := G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B' := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f')
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let C' := G.map₂ (F.chiApp (𝟙 a) f')
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let D' := G.map₂ (F.map₂ (lUnit₂ f'))
  let Tail := (B ≫ C) ≫ D
  let Tail' := (B' ≫ C') ≫ D'
  let TailCore := gammaCoreTail F G f
  let TailCore' := gammaCoreTail F G f'
  let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
  let B0' := G.chiApp (𝟙 (F.obj a)) (F.map₁ f')
  let P := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f)
  let P' := G.map₂ (F.iotaApp a ▷ₜ F.map₁ f')
  let A := p ▷ₜ h
  let A' := p ▷ₜ h'
  let A1 := q ▷ₜ h
  let A1' := q ▷ₜ h'
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let I := (Bicategory.whiskerRightIso (whiskerRightComp p q h) Tail) ≪≫ (α_ A A1 Tail)
  let I' := (Bicategory.whiskerRightIso (whiskerRightComp p q h') Tail') ≪≫ (α_ A' A1' Tail')
  let J := Bicategory.whiskerLeftIso A1 (α_ B C D) ≪≫ (α_ A1 B (C ≫ D)).symm
  let J' := Bicategory.whiskerLeftIso A1' (α_ B' C' D') ≪≫ (α_ A1' B' (C' ≫ D')).symm
  let Jouter := Bicategory.whiskerLeftIso A J
  let Jouter' := Bicategory.whiskerLeftIso A' J'
  let K := I ≪≫ Jouter
  let K' := I' ≪≫ Jouter'
  let L := gammaCoreContext F G f
  let L' := gammaCoreContext F G f'
  let M := Bicategory.whiskerLeftIso A (α_ B0 P TailCore) ≪≫ (α_ A B0 (P ≫ TailCore)).symm
  let M' := Bicategory.whiskerLeftIso A' (α_ B0' P' TailCore') ≪≫ (α_ A' B0' (P' ≫ TailCore')).symm
  let C_ := gammaCollapse F G f
  let C_' := gammaCollapse F G f'
  have hStage := gammaExpand_staged_naturality F G u
  have hRawIso : gammaExpandRaw F G f = (((K ≪≫ L) ≪≫ M) ≪≫ C_) := by
    dsimp only [gammaExpandRaw, compGammaExpandRaw, K, L, M, C_, I, Jouter, J, A, A1,
      Tail, TailCore, B0, P, B, C, D, p, q, h, gammaCoreTail, gammaCoreOuter, gammaPrefix,
      gammaMappedSrc, gammaCollapse, gammaSrcSplit, gammaCoreContext, gammaCore,
      gammaCorePastingCompare, gammaCoreSourceCompare, gammaCoreRaw]
    rfl
  have hRaw : HEq (gammaExpandRaw F G f).hom (((K.hom ≫ L.hom) ≫ M.hom) ≫ C_.hom) :=
    heq_of_eq (congrArg Iso.hom hRawIso)
  have hRawPrimeIso : gammaExpandRaw F G f' = (((K' ≪≫ L') ≪≫ M') ≪≫ C_') := by
    dsimp only [gammaExpandRaw, compGammaExpandRaw, K', L', M', C_', I', Jouter', J', A', A1',
      Tail', TailCore', B0', P', B', C', D', p, q, h', gammaCoreTail, gammaCoreOuter, gammaPrefix,
      gammaMappedSrc, gammaCollapse, gammaSrcSplit, gammaCoreContext, gammaCore,
      gammaCorePastingCompare, gammaCoreSourceCompare, gammaCoreRaw]
    rfl
  have hRawPrime : HEq (gammaExpandRaw F G f').hom (((K'.hom ≫ L'.hom) ≫ M'.hom) ≫ C_'.hom) :=
    heq_of_eq (congrArg Iso.hom hRawPrimeIso)
  rw! (castMode := .all) (castTransparency := .all) [hRaw, hRawPrime] at *
  exact hStage

private lemma gammaExpandRaw_src_eq (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :
    ((G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)) ▷ₜ G.map₁ (F.map₁ f)) ≫
        ((G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f) ≫ G.map₂ (F.chiApp (𝟙 a) f)) ≫
          G.map₂ (F.map₂ (lUnit₂ f))) =
      (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrc f := by
  simp only [TrihomData.gammaSrc, TrihomData.comp_iotaApp, TrihomData.comp_chiApp,
    TrihomData.comp_map₁, TrihomData.comp_map₂, TrihomData.comp_obj]
  rfl

private lemma gammaExpandRaw_tgt_eq (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) :
    (G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f) ≫ G.chiApp (𝟙 (F.obj a)) (F.map₁ f)) ≫
        G.map₂ ((F.iotaApp a ▷ₜ F.map₁ f) ≫ (F.chiApp (𝟙 a) f ≫ F.toTrihomData.map₂ (lUnit₂ f))) =
      gammaBeforeF F G f := by
  simp only [TrihomData.gammaSrc, gammaBeforeF, gammaPrefix]

private lemma gammaExpand_heq (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) : HEq (gammaExpandRaw F G f) (gammaExpand F G f) := by
  unfold gammaExpand gammaExpandRaw compGammaExpand compGammaExpandRaw
  let n := gammaExpandRaw F G f
  let A := G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let Y := ((G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)) ▷ₜ G.map₁ (F.map₁ f)) ≫ ((B ≫ C) ≫ D)
  let Z := (A ≫ B0) ≫ G.map₂ ((F.iotaApp a ▷ₜ F.map₁ f) ≫ (F.chiApp (𝟙 a) f ≫
    F.toTrihomData.map₂ (lUnit₂ f)))
  let Y' := (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrc f
  let Z' := gammaBeforeF F G f
  have hY : Y = Y' := by
    dsimp only [Y, Y']
    simp only [TrihomData.gammaSrc, TrihomData.comp_iotaApp, TrihomData.comp_chiApp,
      TrihomData.comp_map₁, TrihomData.comp_map₂, TrihomData.comp_obj,
      ]
    dsimp only [B, C, D]
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z']
    simp only [TrihomData.gammaSrc,
      gammaBeforeF, gammaPrefix]
    dsimp only [A, B0]
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
    rfl
  set_option backward.isDefEq.respectTransparency false in
    change HEq n (cast hType n)
  exact (cast_heq hType n).symm

private lemma gammaExpand_hom_heq (F : TrihomCells S T) (G : TrihomCells T U) {a b : S}
    (f : a ⟶ b) : HEq (gammaExpand F G f).hom (gammaExpandRaw F G f).hom := by
  unfold gammaExpand gammaExpandRaw compGammaExpand compGammaExpandRaw
  let n := gammaExpandRaw F G f
  let A := G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f)
  let B := G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f)
  let B0 := G.chiApp (𝟙 (F.obj a)) (F.map₁ f)
  let C := G.map₂ (F.chiApp (𝟙 a) f)
  let D := G.map₂ (F.map₂ (lUnit₂ f))
  let Y := ((G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)) ▷ₜ G.map₁ (F.map₁ f)) ≫ ((B ≫ C) ≫ D)
  let Z := (A ≫ B0) ≫ G.map₂ ((F.iotaApp a ▷ₜ F.map₁ f) ≫ (F.chiApp (𝟙 a) f ≫
    F.toTrihomData.map₂ (lUnit₂ f)))
  let Y' := (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrc f
  let Z' := gammaBeforeF F G f
  have hY : Y = Y' := by
    dsimp only [Y, Y']
    simp only [TrihomData.gammaSrc, TrihomData.comp_iotaApp, TrihomData.comp_chiApp,
      TrihomData.comp_map₁, TrihomData.comp_map₂, TrihomData.comp_obj,
      ]
    dsimp only [B, C, D]
    rfl
  have hZ : Z = Z' := by
    dsimp only [Z, Z']
    simp only [TrihomData.gammaSrc,
      gammaBeforeF, gammaPrefix]
    dsimp only [A, B0]
  exact _root_.CategoryTheory.heq_iso_hom hY.symm hZ.symm (gammaExpand_heq F G f).symm


private lemma compGammaSrcNat_hom_heq (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
    let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
    let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
    let _nB := G.toTrihomData.chiNatWhiskerLeft (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₂ u)
    let _nC := G.toTrihomData.mapSquare (F.toTrihomData.chiNatWhiskerLeft (𝟙 a) u)
    let _nD := G.toTrihomData.mapSquare (F.toTrihomData.mapSquare (lUnitNat u))
    let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
    let nTail := gammaExpandTailNat F G u
    HEq ((TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrcNat u)
      (Bicategory.twoFactorNaturalityIso nPQ nTail).hom := by
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let nB := G.toTrihomData.chiNatWhiskerLeft (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₂ u)
  let nC := G.toTrihomData.mapSquare (F.toTrihomData.chiNatWhiskerLeft (𝟙 a) u)
  let nD := G.toTrihomData.mapSquare (F.toTrihomData.mapSquare (lUnitNat u))
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nTail := gammaExpandTailNat F G u
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let isoK := TrihomData.gammaSrcNatIso K u
  have hIota : K.iotaApp a = p ≫ q := by
    dsimp only [K, p, q]
    exact TrihomData.comp_iotaApp F.toTrihomData G.toTrihomData a
  have hLead : HEq (squareTensorRight (TrihomData.slideIota (K.iotaApp a)) (K.map₂ u)) nPQ := by
    have heIota : HEq (K.iotaApp a) (p ≫ q) := heq_of_eq hIota
    have heMap2 : HEq (K.map₂ u) w := by rfl
    simp only [K, p, q, w, nPQ, TrihomData.comp_obj, TrihomData.comp_map₁,
      TrihomData.comp_map₂] at heIota heMap2 ⊢
    cases heIota
    cases heMap2
    exact HEq.rfl
  have hTail :
    HEq (Bicategory.twoFactorNaturalityIso (K.chiNatWhiskerLeft (𝟙 a) u) (K.mapSquare (lUnitNat
      u))) nTail := by
    dsimp only [nTail, gammaExpandTailNat]
    have heSq : HEq (K.mapSquare (lUnitNat u)) nD := heq_of_eq
      (TrihomData.comp_mapSquare F.toTrihomData G.toTrihomData (lUnitNat u))
    have hChi : HEq (K.chiNatWhiskerLeft (𝟙 a) u) (Bicategory.twoFactorNaturalityIso nB nC) :=
      TrihomData.comp_chiNatWhiskerLeft F.toTrihomData G.toTrihomData (𝟙 a) u
    have hX : K.map₁ (𝟙 a) ◁ₜ K.map₂ u = G.toTrihomData.map₁ (F.toTrihomData.map₁ (𝟙 a)) ◁ₜ
      G.toTrihomData.map₂ (F.toTrihomData.map₂ u) := by
      change G.toTrihomData.map₁ (F.toTrihomData.map₁ (𝟙 a)) ◁ₜ
        G.toTrihomData.map₂ (F.toTrihomData.map₂ u) =
          G.toTrihomData.map₁ (F.toTrihomData.map₁ (𝟙 a)) ◁ₜ
            G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
      rfl
    have hA' : K.chiApp (𝟙 a) f' =
      G.toTrihomData.chiApp (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₁ f') ≫
        G.toTrihomData.map₂ (F.toTrihomData.chiApp (𝟙 a) f') := by
      dsimp only [K]
      exact TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (𝟙 a) f'
    have hA : K.chiApp (𝟙 a) f =
      G.toTrihomData.chiApp (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₁ f) ≫
        G.toTrihomData.map₂ (F.toTrihomData.chiApp (𝟙 a) f) := by
      dsimp only [K]
      exact TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (𝟙 a) f
    have hY : K.map₂ (𝟙 a ◁ₜ u) = G.toTrihomData.map₂ (F.toTrihomData.map₂ (𝟙 a ◁ₜ u)) := by
      change G.toTrihomData.map₂ (F.toTrihomData.map₂ (𝟙 a ◁ₜ u)) =
        G.toTrihomData.map₂ (F.toTrihomData.map₂ (𝟙 a ◁ₜ u))
      rfl
    have hB' : K.map₂ (lUnit₂ f') = G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f')) := by
      change G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f')) =
        G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f'))
      rfl
    have hB₀ : K.map₂ (lUnit₂ f) = G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f)) := by
      change G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f)) =
        G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f))
      rfl
    have hZ : K.map₂ u = G.toTrihomData.map₂ (F.toTrihomData.map₂ u) := by
      change G.toTrihomData.map₂ (F.toTrihomData.map₂ u) =
        G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
      rfl
    exact Bicategory.twoFactorNaturalityIso_heq hX hA' hA hY hB' hB₀ hZ hChi heSq
  have hSrcIso : HEq isoK (Bicategory.twoFactorNaturalityIso nPQ nTail) := by
    dsimp only [isoK, TrihomData.gammaSrcNatIso]
    have hX : 𝟙 (𝟙 (K.obj a)) ⊗ₜ K.map₂ u = 𝟙 (𝟙 (G.toTrihomData.obj (F.toTrihomData.obj a))) ⊗ₜ
      w := by
      change 𝟙 (𝟙 (G.toTrihomData.obj (F.toTrihomData.obj a))) ⊗ₜ
        G.toTrihomData.map₂ (F.toTrihomData.map₂ u) =
          𝟙 (𝟙 (G.toTrihomData.obj (F.toTrihomData.obj a))) ⊗ₜ w
      rfl
    have hA' : K.iotaApp a ▷ₜ K.map₁ f' = (p ≫ q) ▷ₜ
      G.toTrihomData.map₁ (F.toTrihomData.map₁ f') := by
      dsimp only [K]
      rw [hIota]
      change (p ≫ q) ▷ₜ G.toTrihomData.map₁ (F.toTrihomData.map₁ f') = (p ≫ q) ▷ₜ
        G.toTrihomData.map₁ (F.toTrihomData.map₁ f')
      rfl
    have hA : K.iotaApp a ▷ₜ K.map₁ f = (p ≫ q) ▷ₜ G.toTrihomData.map₁ (F.toTrihomData.map₁ f) := by
      dsimp only [K]
      rw [hIota]
      change (p ≫ q) ▷ₜ G.toTrihomData.map₁ (F.toTrihomData.map₁ f) = (p ≫ q) ▷ₜ
        G.toTrihomData.map₁ (F.toTrihomData.map₁ f)
      rfl
    have hY : 𝟙 (K.map₁ (𝟙 a)) ⊗ₜ K.map₂ u = 𝟙 (G.toTrihomData.map₁ (F.toTrihomData.map₁ (𝟙 a))) ⊗ₜ
      w := by
      change 𝟙 (G.toTrihomData.map₁ (F.toTrihomData.map₁ (𝟙 a))) ⊗ₜ
        G.toTrihomData.map₂ (F.toTrihomData.map₂ u) =
          𝟙 (G.toTrihomData.map₁ (F.toTrihomData.map₁ (𝟙 a))) ⊗ₜ w
      rfl
    have hB' : K.chiApp (𝟙 a) f' ≫ K.map₂ (lUnit₂ f') =
      (G.toTrihomData.chiApp (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₁ f') ≫
        G.toTrihomData.map₂ (F.toTrihomData.chiApp (𝟙 a) f')) ≫
          G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f')) := by
      change (TrihomData.comp F.toTrihomData G.toTrihomData).chiApp (𝟙 a) f' ≫
        (TrihomData.comp F.toTrihomData G.toTrihomData).map₂ (lUnit₂ f') = _
      rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (𝟙 a) f',
        TrihomData.comp_map₂ F.toTrihomData G.toTrihomData (lUnit₂ f')]
      rfl
    have hB₀ : K.chiApp (𝟙 a) f ≫ K.map₂ (lUnit₂ f) =
      (G.toTrihomData.chiApp (F.toTrihomData.map₁ (𝟙 a)) (F.toTrihomData.map₁ f) ≫
        G.toTrihomData.map₂ (F.toTrihomData.chiApp (𝟙 a) f)) ≫
          G.toTrihomData.map₂ (F.toTrihomData.map₂ (lUnit₂ f)) := by
      change (TrihomData.comp F.toTrihomData G.toTrihomData).chiApp (𝟙 a) f ≫
        (TrihomData.comp F.toTrihomData G.toTrihomData).map₂ (lUnit₂ f) = _
      rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (𝟙 a) f,
        TrihomData.comp_map₂ F.toTrihomData G.toTrihomData (lUnit₂ f)]
      rfl
    have hZ : K.map₂ u = w := by
      change G.toTrihomData.map₂ (F.toTrihomData.map₂ u) = w
      rfl
    exact Bicategory.twoFactorNaturalityIso_heq hX hA' hA hY hB' hB₀ hZ hLead hTail
  have hSrcIsoHom : HEq isoK.hom (Bicategory.twoFactorNaturalityIso nPQ nTail).hom := by
    exact _root_.CategoryTheory.heq_iso_hom
      (by dsimp only [isoK, K, TrihomData.gammaSrcNatIso, nPQ, nTail, gammaExpandTailNat,
        TrihomData.gammaSrc]
          rw [hIota]
          rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (𝟙 a) f']
          dsimp only [TrihomData.comp_map₁, TrihomData.comp_map₂, TrihomData.comp_obj,
            TrihomData.comp_iotaApp]
          rfl)
      (by dsimp only [isoK, K, TrihomData.gammaSrcNatIso, nPQ, nTail, gammaExpandTailNat,
        TrihomData.gammaSrc]
          rw [hIota]
          rw [TrihomData.comp_chiApp F.toTrihomData G.toTrihomData (𝟙 a) f]
          dsimp only [TrihomData.comp_map₁, TrihomData.comp_map₂, TrihomData.comp_obj,
            TrihomData.comp_iotaApp]
          rfl)
      hSrcIso
  have hDataHom : isoK.hom = K.gammaSrcNat u := TrihomData.gammaSrcNatIso_hom K u
  have heData : HEq (K.gammaSrcNat u) isoK.hom := heq_of_eq hDataHom.symm
  exact heData.trans hSrcIsoHom

private lemma gammaExpand_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (K.gammaSrcNat u) ≫ ((gammaExpand F G f).hom ▷ K.map₂ u) =
      ((𝟙 (K.obj a) ◁ₜ K.map₂ u) ◁ (gammaExpand F G f').hom) ≫
        (gammaBeforeFNat F G u).hom := by
  dsimp only
  have hChi : (TrihomData.comp F.toTrihomData G.toTrihomData).chiNatWhiskerLeft (𝟙 a) u =
      TrihomData.compChiNatWhiskerLeftPasting F.toTrihomData G.toTrihomData (𝟙 a) u :=
    TrihomData.comp_chiNatWhiskerLeft_eq F.toTrihomData G.toTrihomData (𝟙 a) u
  have hChiRawHEq :=
    (heq_of_eq hChi).trans
      (TrihomData.compChiNatWhiskerLeftPasting_heq F.toTrihomData G.toTrihomData (𝟙 a) u)
  have hExpand : HEq (gammaExpand F G f) (gammaExpandRaw F G f) :=
    (gammaExpand_heq F G f).symm
  have hExpandPrime : HEq (gammaExpand F G f') (gammaExpandRaw F G f') :=
    (gammaExpand_heq F G f').symm
  have hSq : ((TrihomData.comp F.toTrihomData G.toTrihomData).mapSquare (lUnitNat u)) =
      (G.mapSquare (F.mapSquare (lUnitNat u))) :=
    TrihomData.comp_mapSquare F.toTrihomData G.toTrihomData (lUnitNat u)
  have hRaw := gammaExpandRaw_naturality F G u
  have hExpandHom : HEq (gammaExpand F G f).hom (gammaExpandRaw F G f).hom :=
    gammaExpand_hom_heq F G f
  have hExpandPrimeHom : HEq (gammaExpand F G f').hom (gammaExpandRaw F G f').hom :=
    gammaExpand_hom_heq F G f'
  have hSrcHom := compGammaSrcNat_hom_heq F G u
  let p := G.toTrihomData.iotaApp (F.toTrihomData.obj a)
  let q := G.toTrihomData.map₂ (F.toTrihomData.iotaApp a)
  let w := G.toTrihomData.map₂ (F.toTrihomData.map₂ u)
  let nPQ := squareTensorRight (TrihomData.slideIota (p ≫ q)) w
  let nTail := gammaExpandTailNat F G u
  let X0 := 𝟙 (𝟙 (G.obj (F.obj a))) ⊗ₜ w
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  have hSrcHom' : HEq (K.gammaSrcNat u) (Bicategory.twoFactorNaturalityIso nPQ nTail).hom := by
    simpa only [K] using hSrcHom
  have hp : HEq (K.map₂ u) w := by dsimp only [K, w, TrihomData.comp_map₂]; rfl
  have hpRight : HEq (𝟙 (K.obj a) ◁ₜ K.map₂ u) X0 := by
    dsimp only [K, X0, w, TrihomData.comp_obj, TrihomData.comp_map₂]; rfl
  have hSrcF : HEq (K.gammaSrc f) (((G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)) ▷ₜ
    G.map₁ (F.map₁ f)) ≫ ((G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f) ≫ G.map₂ (F.chiApp (𝟙 a) f)) ≫
      G.map₂ (F.map₂ (lUnit₂ f)))) :=
    heq_of_eq (gammaExpandRaw_src_eq F G f).symm
  have hSrcF' : HEq (K.gammaSrc f') (((G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)) ▷ₜ
    G.map₁ (F.map₁ f')) ≫ ((G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f') ≫ G.map₂ (F.chiApp (𝟙 a) f')) ≫
      G.map₂ (F.map₂ (lUnit₂ f')))) :=
    heq_of_eq (gammaExpandRaw_src_eq F G f').symm
  have hTgtF : HEq (gammaBeforeF F G f) ((G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f) ≫
    G.chiApp (𝟙 (F.obj a)) (F.map₁ f)) ≫ G.map₂ ((F.iotaApp a ▷ₜ F.map₁ f) ≫ (F.chiApp (𝟙 a) f ≫
      F.map₂ (lUnit₂ f)))) :=
    heq_of_eq (gammaExpandRaw_tgt_eq F G f).symm
  have hTgtF' : HEq (gammaBeforeF F G f') ((G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f') ≫
    G.chiApp (𝟙 (F.obj a)) (F.map₁ f')) ≫ G.map₂ ((F.iotaApp a ▷ₜ F.map₁ f') ≫ (F.chiApp (𝟙 a) f' ≫
      F.map₂ (lUnit₂ f')))) :=
    heq_of_eq (gammaExpandRaw_tgt_eq F G f').symm
  have hNatSrc : HEq ((𝟙 (K.obj a) ◁ₜ K.map₂ u) ≫ K.gammaSrc f') (X0 ≫ ((G.iotaApp (F.obj a) ≫
    G.map₂ (F.iotaApp a)) ▷ₜ G.map₁ (F.map₁ f') ≫ ((G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f') ≫
      G.map₂ (F.chiApp (𝟙 a) f')) ≫ G.map₂ (F.map₂ (lUnit₂ f'))))) :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hpRight) (eq_of_heq hSrcF'))
  have hNatMid : HEq (K.gammaSrc f ≫ K.map₂ u) (((G.iotaApp (F.obj a) ≫ G.map₂ (F.iotaApp a)) ▷ₜ
    G.map₁ (F.map₁ f) ≫ ((G.chiApp (F.map₁ (𝟙 a)) (F.map₁ f) ≫ G.map₂ (F.chiApp (𝟙 a) f)) ≫
      G.map₂ (F.map₂ (lUnit₂ f)))) ≫ w) :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hSrcF) (eq_of_heq hp))
  have hBeforeSrc : HEq ((𝟙 (K.obj a) ◁ₜ K.map₂ u) ≫ gammaBeforeF F G f') (X0 ≫
    ((G.iotaApp (F.obj a) ▷ₜ G.map₁ (F.map₁ f') ≫ G.chiApp (𝟙 (F.obj a)) (F.map₁ f')) ≫
      G.map₂ ((F.iotaApp a ▷ₜ F.map₁ f') ≫ (F.chiApp (𝟙 a) f' ≫ F.map₂ (lUnit₂ f'))))) :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hpRight) (eq_of_heq hTgtF'))
  have hBeforeTgt : HEq (gammaBeforeF F G f ≫ K.map₂ u) (((G.iotaApp (F.obj a) ▷ₜ
    G.map₁ (F.map₁ f) ≫ G.chiApp (𝟙 (F.obj a)) (F.map₁ f)) ≫ G.map₂ ((F.iotaApp a ▷ₜ F.map₁ f) ≫
      (F.chiApp (𝟙 a) f ≫ F.map₂ (lUnit₂ f)))) ≫ w) :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hTgtF) (eq_of_heq hp))
  have hExpandRightWhisker : HEq ((gammaExpand F G f).hom ▷ K.map₂ u) ((gammaExpandRaw F G f).hom ▷
    w) := by
    apply Bicategory.whiskerRightCell_heq rfl rfl rfl
    · exact hSrcF
    · exact hTgtF
    · exact hExpandHom
    · exact hp
  have hExpandPrimeLeftWhisker : HEq ((𝟙 (K.obj a) ◁ₜ K.map₂ u) ◁ (gammaExpand F G f').hom) (X0 ◁
    (gammaExpandRaw F G f').hom) := by
    apply Bicategory.whiskerLeftCell_heq rfl rfl rfl
    · exact hpRight
    · exact hSrcF'
    · exact hTgtF'
    · exact hExpandPrimeHom
  have hLeft : HEq ((K.gammaSrcNat u) ≫ ((gammaExpand F G f).hom ▷ K.map₂ u))
      ((Bicategory.twoFactorNaturalityIso nPQ nTail).hom ≫ ((gammaExpandRaw F G f).hom ▷ w)) := by
    apply _root_.CategoryTheory.heq_comp
      (eq_of_heq hNatSrc) (eq_of_heq hNatMid) (eq_of_heq hBeforeTgt)
    · exact hSrcHom'
    · exact hExpandRightWhisker
  have hRight : HEq (((𝟙 (K.obj a) ◁ₜ K.map₂ u) ◁ (gammaExpand F G f').hom) ≫
    (gammaBeforeFNat F G u).hom)
      ((X0 ◁ (gammaExpandRaw F G f').hom) ≫ (gammaBeforeFNat F G u).hom) := by
    apply _root_.CategoryTheory.heq_comp
      (eq_of_heq hNatSrc) (eq_of_heq hBeforeSrc) (eq_of_heq hBeforeTgt)
    · exact hExpandPrimeLeftWhisker
    · exact HEq.rfl
  apply eq_of_heq
  exact hLeft.trans ((heq_of_eq hRaw).trans hRight.symm)

/-- `compGamma` is the composite of the four stages.  Definitional, but stated so
that `compGamma_naturality` can rewrite by it without unfolding `Cells`. -/
private lemma compGamma_hom (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (compGamma F G f).hom =
      ((gammaExpand F G f).hom ≫ (gammaMapF F G f).hom) ≫
        (gammaMapG F G f).hom := by
  change (compGamma F G f).hom = ((gammaExpand F G f ≪≫ gammaMapF F G f) ≪≫ gammaMapG F G f).hom
  dsimp only [compGamma, gammaExpand, gammaMapF, gammaAssoc, gammaMapG]
  simp only [TrihomData.comp_obj, TrihomData.comp_map₁,
    ]
  set_option backward.isDefEq.respectTransparency false in
    rfl

/-- Naturality of the composite left-unit modification `γ^{G∘F}`.

Together with `compGamma` this is the full modification datum: for every 2-cell
`u : f ⟶ f'` the square relating `K.gammaSrcNat` and `K.gammaTgtNat` through
`compGamma` commutes, where `K = TrihomData.comp F G`. -/
lemma compGamma_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (𝟙 (K.obj a) ◁ₜ K.map₂ u) ◁ (compGamma F G f').hom ≫
        K.gammaTgtNat u =
      K.gammaSrcNat u ≫ (compGamma F G f).hom ▷ K.map₂ u := by
  dsimp only
  symm
  rw! [compGamma_hom F G f, compGamma_hom F G f']
  exact Bicategory.threeStepNaturality
    (nA := (TrihomData.comp F.toTrihomData G.toTrihomData).gammaSrcNat u)
    (nB := (gammaBeforeFNat F G u).hom)
    (nC := (gammaAfterFNat F G u).hom)
    (nD := (TrihomData.comp F.toTrihomData G.toTrihomData).gammaTgtNat u)
    (i₀ := (gammaExpand F G f).hom) (i₁ := (gammaExpand F G f').hom)
    (j₀ := (gammaMapF F G f).hom) (j₁ := (gammaMapF F G f').hom)
    (k₀ := (gammaMapG F G f).hom) (k₁ := (gammaMapG F G f').hom)
    (gammaExpand_naturality F G u) (gammaMapF_naturality F G u)
    (gammaMapG_naturality F G u)

end TrihomCells

end Tricategory

end CategoryTheory
