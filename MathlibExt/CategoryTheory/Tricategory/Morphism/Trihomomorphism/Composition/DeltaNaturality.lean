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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Cells
import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.NaturalityTools
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
import MathlibExt.CategoryTheory.Bicategory.Normalize.Structural
import MathlibExt.CategoryTheory.Tricategory.Tactic.Coherence

/-!
# Trihomomorphism composition — full naturality of the composite `δ`

Gurski *An algebraic theory of tricategories*, Section 4.1.

Full naturality of the composite right-unit modification `δ^{G∘F}` (C2.1a endpoint).

The private prefix `compDelta_prefix_naturality` below covers stages
1–4 (expand, apply `F.delta`, split, apply `G.delta`); the public
`compDelta_naturality` endpoint chains that prefix with the private
`deltaCollapse_naturality` proof for the collapse encoded by `compDelta`.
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

/-- Move a left-factor cell past an independent two-factor cell, with the
associators exposed on both sides. -/
private lemma reassocWhiskerExchange
    {B : Type uB} [Bicategory.{wB, vB} B]
    {o₀ o₁ o₂ o₃ o₄ : B}
    {X X' : o₀ ⟶ o₁} (k : X ⟶ X')
    {C : o₁ ⟶ o₂} {D : o₂ ⟶ o₃}
    {A : o₁ ⟶ o₄} {E : o₄ ⟶ o₃}
    (j : C ≫ D ⟶ A ≫ E) :
    (α_ X C D).hom ≫
        (X ◁ j) ≫
        (α_ X A E).inv ≫
        ((k ▷ A) ▷ E) =
      ((k ▷ C) ▷ D) ≫
        (α_ X' C D).hom ≫
        (X' ◁ j) ≫
        (α_ X' A E).inv := by
  rw [← Bicategory.associator_inv_naturality_left k A E]
  slice_lhs 2 3 =>
    rw [Bicategory.whisker_exchange k j]
  slice_lhs 1 2 =>
    rw [← Bicategory.associator_naturality_left k C D]
  simp only [Category.assoc]

/-- Naturality of inverse `whiskerLeftComp` against `squareTensorRight` with a
`slideIota` first-slot square. -/
private theorem deltaWhiskerLeftComp_squareTensorRight_naturality
    {V : Type*} [TricategoryData V]
    {a b c : V} {m n : a ⟶ b} (w : m ⟶ n)
    {g h k : b ⟶ c} (p : g ⟶ h) (q : h ⟶ k) :
    (Bicategory.twoFactorNaturalityIso
      (squareTensorRight (Tricategory.TrihomData.slideIota w) p).symm
      (squareTensorRight (Tricategory.TrihomData.slideIota w) q).symm).hom ≫
        (((whiskerLeftComp m p q).symm).hom ▷ (w ⊗ₜ 𝟙 k)) =
      ((w ⊗ₜ 𝟙 g) ◁ ((whiskerLeftComp n p q).symm).hom) ≫
        ((squareTensorRight (Tricategory.TrihomData.slideIota w) (p ≫ q)).symm).hom := by
  let H := TricategoryStruct.comp' (a := a) (b := b) (c := c)
  let X : (m, g) ⟶ (n, g) := (w, 𝟙 g)
  let A' : (n, g) ⟶ (n, h) := (𝟙 n, p)
  let A : (m, g) ⟶ (m, h) := (𝟙 m, p)
  let Y : (m, h) ⟶ (n, h) := (w, 𝟙 h)
  let B' : (n, h) ⟶ (n, k) := (𝟙 n, q)
  let B₀ : (m, h) ⟶ (m, k) := (𝟙 m, q)
  let Z : (m, k) ⟶ (n, k) := (w, 𝟙 k)
  let C' : (n, g) ⟶ (n, k) := (𝟙 n, p ≫ q)
  let C₀ : (m, g) ⟶ (m, k) := (𝟙 m, p ≫ q)
  let nP : X ≫ A' ≅ A ≫ Y :=
    Iso.prod ((ρ_ w) ≪≫ (λ_ w).symm) (Tricategory.TrihomData.slideIota p)
  let nQ : Y ≫ B' ≅ B₀ ≫ Z :=
    Iso.prod ((ρ_ w) ≪≫ (λ_ w).symm) (Tricategory.TrihomData.slideIota q)
  let nPQ : X ≫ C' ≅ C₀ ≫ Z :=
    Iso.prod ((ρ_ w) ≪≫ (λ_ w).symm)
      (Tricategory.TrihomData.slideIota (p ≫ q))
  let d₀ : C₀ ≅ A ≫ B₀ :=
    Iso.prod ((λ_ (𝟙 m)).symm) (Iso.refl (p ≫ q))
  let d₁ : C' ≅ A' ≫ B' :=
    Iso.prod ((λ_ (𝟙 n)).symm) (Iso.refl (p ≫ q))
  let nRaw := Bicategory.twoFactorNaturalityIso
      (o₀ := (m, g)) (o₁ := (n, g)) (o₂ := (m, h))
      (o₃ := (n, h)) (o₄ := (m, k)) (o₅ := (n, k))
      (X := X) (A' := A') (A := A) (Y := Y)
      (B' := B') (B₀ := B₀) (Z := Z) nP nQ
  have hRebase :
      nPQ.hom ≫ (d₀.hom ▷ Z) =
        (X ◁ d₁.hom) ≫ nRaw.hom := by
    dsimp only [X, A', A, Y, B', B₀, Z, C', C₀,
      nPQ, d₀, d₁, nRaw, nP, nQ]
    simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
    apply Prod.ext
    · simp only [prod_comp, prod_Hom, Iso.prod_hom, Iso.trans_hom, Iso.symm_hom,
        Iso.refl_hom, unitors_inv_equal, prod_whiskerRight_fst, whiskerRight_id,
        Category.id_comp, Iso.hom_inv_id, Category.comp_id, prod_whiskerRight_snd,
        Category.assoc, prod_whiskerLeft_fst, prod_associator_inv_fst,
        prod_whiskerLeft_snd, whiskerLeft_comp, whiskerLeft_rightUnitor,
        id_whiskerLeft, Iso.hom_inv_id_assoc, prod_associator_inv_snd,
        prod_associator_hom_fst, prod_associator_hom_snd, Iso.inv_hom_id_assoc,
        whiskerLeft_id, whiskerLeft_rightUnitor_inv, Iso.cancel_iso_hom_left,
        Iso.cancel_iso_inv_left]
      bicategory
    · dsimp [Tricategory.TrihomData.slideIota]
      simp
  have hMapped := Pseudofunctor.mapSquare_hom_congr H nPQ
    nRaw d₀ d₁ hRebase
  set_option backward.isDefEq.respectTransparency false in
    have key := Pseudofunctor.map_twoFactorNaturalityIso
      (o₀ := (m, g)) (o₁ := (n, g)) (o₂ := (m, h))
      (o₃ := (n, h)) (o₄ := (m, k)) (o₅ := (n, k))
      (X := X) (A' := A') (A := A) (Y := Y)
      (B' := B') (B₀ := B₀) (Z := Z) H nP nQ
  -- Forward core: the `.symm` squares against forward `whiskerLeftComp`
  -- factors, by the product route. Each goal factor is identified with its
  -- `H`-image (tensors/whiskers are definitional; the `.symm` squares need
  -- direct square-tensor unfolding plus product-iso normalization), then
  -- `hMapped` and `key` close the `H`-form pasting.
  have eX : w ⊗ₜ 𝟙 g = H.map X := rfl
  have eZ : w ⊗ₜ 𝟙 k = H.map Z := rfl
  have eW₀ : whiskerLeftComp m p q = H.map₂Iso d₀ ≪≫ H.mapComp A B₀ := rfl
  have eW₁ : whiskerLeftComp n p q = H.map₂Iso d₁ ≪≫ H.mapComp A' B' := rfl
  have ePQ : (squareTensorRight (Tricategory.TrihomData.slideIota w) (p ≫ q)).symm =
      H.mapSquare nPQ := by
    apply Iso.ext
    dsimp only [squareTensorRight, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
    dsimp only [H, nPQ, X, C', C₀, Z]
    simp only [Pseudofunctor.mapSquare, Tricategory.TrihomData.slideIota, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  have eP : (squareTensorRight (Tricategory.TrihomData.slideIota w) p).symm =
      H.mapSquare nP := by
    apply Iso.ext
    dsimp only [squareTensorRight, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
    dsimp only [H, nP, X, A', A, Y]
    simp only [Pseudofunctor.mapSquare, Tricategory.TrihomData.slideIota, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  have eQ : (squareTensorRight (Tricategory.TrihomData.slideIota w) q).symm =
      H.mapSquare nQ := by
    apply Iso.ext
    dsimp only [squareTensorRight, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
    dsimp only [H, nQ, Y, B', B₀, Z]
    simp only [Pseudofunctor.mapSquare, Tricategory.TrihomData.slideIota, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  have hA : ((squareTensorRight (Tricategory.TrihomData.slideIota w) (p ≫ q)).symm).hom ≫
        ((whiskerLeftComp m p q).hom ▷ (w ⊗ₜ 𝟙 k)) =
      ((w ⊗ₜ 𝟙 g) ◁ (whiskerLeftComp n p q).hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (squareTensorRight (Tricategory.TrihomData.slideIota w) p).symm
          (squareTensorRight (Tricategory.TrihomData.slideIota w) q).symm).hom := by
    simp only [ePQ, eW₀, eW₁, eP, eQ]
    simp only [Iso.trans_hom, Bicategory.comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← Category.assoc, hMapped]
    simp only [Category.assoc]
    rw [key]
  -- Invert the core to the collapse direction (`isoNaturalityInv` shape:
  -- from `A ≫ B = C ≫ D` derive `D ≫ B⁻¹ = C⁻¹ ≫ A`).
  have hInv : (Bicategory.twoFactorNaturalityIso
        (squareTensorRight (Tricategory.TrihomData.slideIota w) p).symm
        (squareTensorRight (Tricategory.TrihomData.slideIota w) q).symm).hom ≫
          ((whiskerLeftComp m p q).inv ▷ (w ⊗ₜ 𝟙 k)) =
        ((w ⊗ₜ 𝟙 g) ◁ (whiskerLeftComp n p q).inv) ≫
          ((squareTensorRight (Tricategory.TrihomData.slideIota w) (p ≫ q)).symm).hom := by
    calc ((Bicategory.twoFactorNaturalityIso
              (squareTensorRight (Tricategory.TrihomData.slideIota w) p).symm
              (squareTensorRight (Tricategory.TrihomData.slideIota w) q).symm).hom ≫
              ((whiskerLeftComp m p q).inv ▷ (w ⊗ₜ 𝟙 k)))
        = ((((w ⊗ₜ 𝟙 g) ◁ (whiskerLeftComp n p q).inv) ≫
              ((w ⊗ₜ 𝟙 g) ◁ (whiskerLeftComp n p q).hom)) ≫
            (Bicategory.twoFactorNaturalityIso
              (squareTensorRight (Tricategory.TrihomData.slideIota w) p).symm
              (squareTensorRight (Tricategory.TrihomData.slideIota w) q).symm).hom) ≫
          ((whiskerLeftComp m p q).inv ▷ (w ⊗ₜ 𝟙 k)) := by
          simp only [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
            Bicategory.whiskerLeft_id, Category.id_comp]
      _ = ((w ⊗ₜ 𝟙 g) ◁ (whiskerLeftComp n p q).inv) ≫
            ((((w ⊗ₜ 𝟙 g) ◁ (whiskerLeftComp n p q).hom) ≫
              (Bicategory.twoFactorNaturalityIso
                (squareTensorRight (Tricategory.TrihomData.slideIota w) p).symm
                (squareTensorRight (Tricategory.TrihomData.slideIota w) q).symm).hom) ≫
            ((whiskerLeftComp m p q).inv ▷ (w ⊗ₜ 𝟙 k))) := by
          simp only [Category.assoc]
      _ = ((w ⊗ₜ 𝟙 g) ◁ (whiskerLeftComp n p q).inv) ≫
            ((((squareTensorRight (Tricategory.TrihomData.slideIota w) (p ≫ q)).symm).hom ≫
              ((whiskerLeftComp m p q).hom ▷ (w ⊗ₜ 𝟙 k))) ≫
            ((whiskerLeftComp m p q).inv ▷ (w ⊗ₜ 𝟙 k))) := by
          rw [← hA]
      _ = _ := by
          simp only [Category.assoc, ← Bicategory.comp_whiskerRight,
            Iso.hom_inv_id, Bicategory.id_whiskerRight, Category.comp_id]
  exact hInv

/-- Stage tail of `compDelta`: `G`-image of the `ι`-whisker and `χ` factors.
Private stage shape spelling the tail pasting used by `compDelta` in
`Composition/Cells.lean`; kept private here. -/
private def deltaTail (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₁ (F.map₁ f ≫ 𝟙 (F.obj b)) ⟶ G.map₁ (F.map₁ (f ≫ 𝟙 b)) :=
  G.map₂ (F.map₁ f ◁ₜ F.iotaApp b) ≫ G.map₂ (F.chiApp f (𝟙 b))

/-- Stage 1 of `compDelta`: the composite `δ` source is definitionally `G`
applied to `F.deltaSrc`. Private stage shape. -/
private def deltaExpand (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrc f ≅
      G.map₂ (F.deltaSrc f) :=
  Iso.refl _

/-- Stage 2 of `compDelta`: apply `F.delta` under `G.map₂`. Private stage
shape. -/
private def deltaMapF (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₂ (F.deltaSrc f) ≅ G.map₂ (F.deltaTgt f) :=
  G.map₃Iso (F.delta f)

/-- Stage 3 of `compDelta`: split `G.map₂ (F.deltaTgt f)` by the
hom-pseudofunctor comparison. Private stage shape. -/
private def deltaSplit (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₂ (F.deltaTgt f) ≅
      G.map₂ (rUnit₂Inv (F.map₁ f)) ≫ deltaTail F G f :=
  G.mapComp₃ (rUnit₂Inv (F.map₁ f))
    (F.map₁ f ◁ₜ F.iotaApp b) (F.chiApp f (𝟙 b))

/-- Stage 4 of `compDelta`: apply `G.delta` to the head factor. Private stage
shape. -/
private def deltaMapG (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₂ (rUnit₂Inv (F.map₁ f)) ≫ deltaTail F G f ≅
      G.deltaTgt (F.map₁ f) ≫ deltaTail F G f :=
  whiskerRightIso (G.delta (F.map₁ f)) (deltaTail F G f)

/-- Naturality of the tail pasting: pasting via
`twoFactorNaturalityIso` and `mapSquare`. Private stage shape. -/
private def deltaTailNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u ▷ₜ 𝟙 (F.obj b)) ≫ deltaTail F G f' ≅
      deltaTail F G f ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  Bicategory.twoFactorNaturalityIso
    (G.mapSquare (F.iotaInterchange (F.map₂ u)))
    (G.mapSquare (F.chiNatWhiskerRight u (𝟙 b)))

/-- `H.deltaTgtNat` as associator-aware nested two-factor Iso (r140/r141/r155).

Source rebracketer `whiskerLeftIso X (α_ A' B' C').symm`, left-nested
`(rUnit+iota)+chi` core, target `whiskerRightIso (α_ A B C) Z`
(`rfl`-equal to the `(whiskerRightIso (α_).symm Z).symm`). -/
private def deltaTgtNatIsoData (H : TrihomData S T)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    H.map₂ u ≫ H.deltaTgt f' ≅ H.deltaTgt f ≫ H.map₂ (u ▷ₜ 𝟙 b) :=
  whiskerLeftIso (H.map₂ u)
      (α_ (rUnit₂Inv (H.map₁ f')) (H.map₁ f' ◁ₜ H.iotaApp b)
        (H.chiApp f' (𝟙 b))).symm ≪≫
    Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso
        (rUnitInvNat (H.map₂ u)) (H.iotaInterchange (H.map₂ u)))
      (H.chiNatWhiskerRight u (𝟙 b)) ≪≫
    whiskerRightIso
      (α_ (rUnit₂Inv (H.map₁ f)) (H.map₁ f ◁ₜ H.iotaApp b)
        (H.chiApp f (𝟙 b)))
      (H.map₂ (u ▷ₜ 𝟙 b))

private lemma deltaTgtNatIsoData_hom (H : TrihomData S T)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaTgtNatIsoData H u).hom = H.deltaTgtNat u := by
  unfold deltaTgtNatIsoData TrihomData.deltaTgtNat
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
  bicategory

/-- Head comparison iso: `G.deltaTgtNat` at `F.map₂ u` on the real public path.
Private stage shape. -/
private def deltaHeadIso (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ G.deltaTgt (F.map₁ f') ≅
      G.deltaTgt (F.map₁ f) ≫ G.map₂ (F.map₂ u ▷ₜ 𝟙 (F.obj b)) :=
  deltaTgtNatIsoData G.toTrihomData (F.map₂ u)

/-- Naturality of the post-`G.delta` stage object. Private stage shape. -/
private def deltaAfterGNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ (G.deltaTgt (F.map₁ f') ≫ deltaTail F G f') ≅
      (G.deltaTgt (F.map₁ f) ≫ deltaTail F G f) ≫
        G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  Bicategory.twoFactorNaturalityIso (deltaHeadIso F G u) (deltaTailNat F G u)

/-- Naturality of the post-expand stage object. Private stage shape. -/
private def deltaMidSrcNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ G.map₂ (F.deltaSrc f') ≅
      G.map₂ (F.deltaSrc f) ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  G.mapSquare (F.mapSquare (rUnitInvNat u))

/-- Naturality of the post-`F.delta` stage object. Private stage shape. -/
private def deltaMidTgtNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ G.map₂ (F.deltaTgt f') ≅
      G.map₂ (F.deltaTgt f) ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  G.mapSquare (TrihomData.deltaTgtNatIso F.toTrihomData u)

/-- Naturality of the post-split stage object. Private stage shape. -/
private def deltaSplitNat (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫
        (G.map₂ (rUnit₂Inv (F.map₁ f')) ≫ deltaTail F G f') ≅
      (G.map₂ (rUnit₂Inv (F.map₁ f)) ≫ deltaTail F G f) ≫
        G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  Bicategory.twoFactorNaturalityIso
    (G.mapSquare (rUnitInvNat (F.map₂ u))) (deltaTailNat F G u)

/-- Identity whiskers absorb into any naturality hom. Needed for the stage-1
square. -/
private lemma deltaSrcNat_whisker_id (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.deltaSrcNat u ≫ (𝟙 (K.deltaSrc f) ▷ K.map₂ (u ▷ₜ 𝟙 b)) =
      (K.map₂ u ◁ 𝟙 (K.deltaSrc f')) ≫ K.deltaSrcNat u := by
  dsimp only
  calc (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u ≫ (𝟙 _ ▷ _)
      = (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u ≫ 𝟙 _ :=
        congrArg _ (Bicategory.id_whiskerRight _ _)
    _ = (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u :=
        Category.comp_id _
    _ = 𝟙 _ ≫ (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u :=
        (Category.id_comp _).symm
    _ = _ := congrArg (· ≫ (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u)
        (Bicategory.whiskerLeft_id _ _).symm

/-- Head face: `G.delta_naturality` at `F.map₂ u` on the real public path.
Needed for the stage-4 square. -/
private lemma deltaHeadFace (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.mapSquare (rUnitInvNat (F.map₂ u))).hom ≫
        ((G.delta (F.map₁ f)).hom ▷ G.map₂ (F.map₂ u ▷ₜ 𝟙 (F.obj b))) =
      (G.map₂ (F.map₂ u) ◁ (G.delta (F.map₁ f')).hom) ≫
        (deltaHeadIso F G u).hom := by
  simpa only [TrihomData.deltaSrcNat, deltaHeadIso, deltaTgtNatIsoData_hom] using
    (G.delta_naturality (F.map₂ u)).symm

/-- Tail face: the tail naturality commutes with identity comparisons.
Needed for stage 4. -/
private lemma deltaTailFace (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaTailNat F G u).hom ≫
        ((𝟙 (deltaTail F G f)) ▷ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u ▷ₜ 𝟙 (F.obj b)) ◁ (𝟙 (deltaTail F G f'))) ≫
        (deltaTailNat F G u).hom := by
  calc (deltaTailNat F G u).hom ≫ (𝟙 _ ▷ _)
      = (deltaTailNat F G u).hom ≫ 𝟙 _ :=
        congrArg _ (Bicategory.id_whiskerRight _ _)
    _ = (deltaTailNat F G u).hom := Category.comp_id _
    _ = 𝟙 _ ≫ (deltaTailNat F G u).hom := (Category.id_comp _).symm
    _ = _ := congrArg (· ≫ (deltaTailNat F G u).hom)
        (Bicategory.whiskerLeft_id _ _).symm

/-- The `G.delta` whisker as a two-factor comparison hom. Needed for stage 4. -/
private lemma deltaMapG_hom_eq (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (deltaMapG F G f).hom =
      Bicategory.twoFactorComparisonHom (G.delta (F.map₁ f)).hom
        (𝟙 (deltaTail F G f)) := by
  simp only [deltaMapG, Bicategory.whiskerRightIso_hom,
    Bicategory.twoFactorComparisonHom, Bicategory.whiskerLeft_id,
    Category.comp_id]

/-- Stage-1 square: the expand stage is the identity, so its naturality
square is degenerate. The only API used beyond the wrappers is public
`comp_mapSquare` from `Composition/Cells.lean`. -/
private lemma deltaExpand_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.deltaSrcNat u ≫ ((deltaExpand F G f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b)) =
      (K.map₂ u ◁ (deltaExpand F G f').hom) ≫
        (deltaMidSrcNat F G u).hom := by
  dsimp only
  have hN : (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u =
      (deltaMidSrcNat F G u).hom := by
    unfold TrihomData.deltaSrcNat deltaMidSrcNat
    rw [comp_mapSquare]
  have he : (deltaExpand F G f).hom =
      𝟙 ((TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrc f) := rfl
  have he' : (deltaExpand F G f').hom =
      𝟙 ((TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrc f') := rfl
  rw [he, he', ← hN]
  exact deltaSrcNat_whisker_id F G u

/-- `G.mapSquare` applied to `F.delta_naturality`: the `F`-side square is the
`TrihomCells.delta_naturality` field repackaged through
`TrihomData.deltaTgtNatIso_hom`, then mapped through `Pseudofunctor.mapSquare_hom_congr`. -/
private lemma mapSquare_delta_naturality (F : TrihomCells S T)
    (G : TrihomCells T U) {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.mapSquare (F.mapSquare (rUnitInvNat u))).hom ≫
        ((G.map₃Iso (F.delta f)).hom ▷ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (G.map₃Iso (F.delta f')).hom) ≫
        (G.mapSquare (TrihomData.deltaTgtNatIso F.toTrihomData u)).hom := by
  have h : (F.mapSquare (rUnitInvNat u)).hom ≫ ((F.delta f).hom ▷ F.map₂ (u ▷ₜ 𝟙 b)) =
      ((F.map₂ u) ◁ (F.delta f').hom) ≫ (TrihomData.deltaTgtNatIso F.toTrihomData u).hom := by
    rw [TrihomData.deltaTgtNatIso_hom F.toTrihomData u]
    have hSrc : F.deltaSrcNat u = (F.mapSquare (rUnitInvNat u)).hom := rfl
    rw [← hSrc]
    exact (F.delta_naturality u).symm
  exact Pseudofunctor.mapSquare_hom_congr (G.homPf (F.obj a) (F.obj b))
    (F.mapSquare (rUnitInvNat u)) (TrihomData.deltaTgtNatIso F.toTrihomData u)
    (F.delta f) (F.delta f') h

/-- Stage-2 square: naturality of the apply-`F.delta` stage. -/
private lemma deltaMapF_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaMidSrcNat F G u).hom ≫
        ((deltaMapF F G f).hom ▷ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaMapF F G f').hom) ≫
        (deltaMidTgtNat F G u).hom := by
  dsimp only [deltaMidSrcNat, deltaMidTgtNat, deltaMapF]
  exact mapSquare_delta_naturality F G u

/-- Stage-3 square: naturality of the split stage. A direct application of
`Pseudofunctor.map_threeFactorNaturalityIso`. -/
private lemma deltaSplit_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaMidTgtNat F G u).hom ≫
        ((deltaSplit F G f).hom ▷ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaSplit F G f').hom) ≫
        (deltaSplitNat F G u).hom :=
  Pseudofunctor.map_threeFactorNaturalityIso (G.homPf (F.obj a) (F.obj b))
    (rUnitInvNat (F.map₂ u)) (F.iotaInterchange (F.map₂ u))
    (F.chiNatWhiskerRight u (𝟙 b))

/-- Stage-4 square: naturality of the apply-`G.delta` stage, via
`Bicategory.twoFactorNaturalityIso_hom_congr`. -/
private lemma deltaMapG_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaSplitNat F G u).hom ≫
        ((deltaMapG F G f).hom ▷ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaMapG F G f').hom) ≫
        (deltaAfterGNat F G u).hom := by
  rw [deltaMapG_hom_eq F G f, deltaMapG_hom_eq F G f']
  exact Bicategory.twoFactorNaturalityIso_hom_congr
    (G.delta (F.map₁ f)).hom (G.delta (F.map₁ f')).hom
    (𝟙 (deltaTail F G f)) (𝟙 (deltaTail F G f'))
    (G.mapSquare (rUnitInvNat (F.map₂ u))) (deltaHeadIso F G u)
    (deltaTailNat F G u) (deltaTailNat F G u)
    (deltaHeadFace F G u) (deltaTailFace F G u)

/-- Chained stages 1-4: the composite `δ` source naturality commutes with the
four-stage prefix whisker, ending at the post-`G.delta` mediator. Private
chaining step; the theorem below restates this with production terms
only. The consecutive links share mediators syntactically
(`deltaMidSrcNat`, `deltaMidTgtNat`, `deltaSplitNat`); the `K`/`G` 1-cell
heads unify by the definitional `TrihomData.comp_map₂` unfolding. -/
private lemma prefixNaturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.deltaSrcNat u ≫ (((((deltaExpand F G f).hom ≫ (deltaMapF F G f).hom) ≫
        (deltaSplit F G f).hom) ≫ (deltaMapG F G f).hom) ▷ K.map₂ (u ▷ₜ 𝟙 b)) =
      (K.map₂ u ◁ ((((deltaExpand F G f').hom ≫ (deltaMapF F G f').hom) ≫
        (deltaSplit F G f').hom) ≫ (deltaMapG F G f').hom)) ≫
        (deltaAfterGNat F G u).hom := by
  dsimp only
  exact Bicategory.fourStepNaturality
    (nA := (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u)
    (nB := (deltaMidSrcNat F G u).hom)
    (nC := (deltaMidTgtNat F G u).hom)
    (nD := (deltaSplitNat F G u).hom)
    (nE := (deltaAfterGNat F G u).hom)
    (i₀ := (deltaExpand F G f).hom) (i₁ := (deltaExpand F G f').hom)
    (j₀ := (deltaMapF F G f).hom) (j₁ := (deltaMapF F G f').hom)
    (k₀ := (deltaSplit F G f).hom) (k₁ := (deltaSplit F G f').hom)
    (l₀ := (deltaMapG F G f).hom) (l₁ := (deltaMapG F G f').hom)
    (deltaExpand_naturality F G u) (deltaMapF_naturality F G u)
    (deltaSplit_naturality F G u) (deltaMapG_naturality F G u)

/-- Naturality of the composite right-unit modification `δ^{G∘F}` through
stages 1-4 (expand, apply `F.delta`, split, apply `G.delta`).

This is the unconditional prefix closure: the
statement mentions only (`TrihomData.comp`,
`deltaSrcNat`, `map₂`, `map₃Iso`, `mapComp₃`, `delta`, `chiApp`, `iotaApp`,
`rUnit₂Inv`, whisker isos, two-factor pasting, and the live `G.deltaTgtNat`
at `F.map₂ u`). It assumes no collapse square: there are no hypotheses
beyond `F G u`.
The public `compDelta_naturality` endpoint consumes this prefix with the private
`deltaCollapse_naturality` proof for the collapse encoded by `compDelta` as its
last link. -/
private theorem compDelta_prefix_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.deltaSrcNat u ≫ (((((𝟙 (K.deltaSrc f)) ≫ ((G.map₃Iso (F.delta f)).hom)) ≫
        ((G.mapComp₃ (rUnit₂Inv (F.map₁ f)) (F.map₁ f ◁ₜ F.iotaApp b)
          (F.chiApp f (𝟙 b))).hom)) ≫
        ((whiskerRightIso (G.delta (F.map₁ f))
          (G.map₂ (F.map₁ f ◁ₜ F.iotaApp b) ≫
            G.map₂ (F.chiApp f (𝟙 b)))).hom)) ▷ K.map₂ (u ▷ₜ 𝟙 b)) =
      (K.map₂ u ◁ ((((𝟙 (K.deltaSrc f')) ≫ ((G.map₃Iso (F.delta f')).hom)) ≫
        ((G.mapComp₃ (rUnit₂Inv (F.map₁ f')) (F.map₁ f' ◁ₜ F.iotaApp b)
          (F.chiApp f' (𝟙 b))).hom)) ≫
        ((whiskerRightIso (G.delta (F.map₁ f'))
          (G.map₂ (F.map₁ f' ◁ₜ F.iotaApp b) ≫
            G.map₂ (F.chiApp f' (𝟙 b)))).hom))) ≫
        ((Bicategory.twoFactorNaturalityIso
          (deltaTgtNatIsoData G.toTrihomData (F.map₂ u))
          (Bicategory.twoFactorNaturalityIso
            (G.mapSquare (F.iotaInterchange (F.map₂ u)))
            (G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))))).hom) := by
  exact prefixNaturality F G u

/-- The composite-spelled target of the raw collapse, before transport to
`(comp F G).deltaTgt`. -/
private def deltaCompTgtExpanded (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.map₁ (F.map₁ f) ⟶ G.map₁ (F.map₁ (f ≫ 𝟙 b)) := by
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let BK := G.map₁ x ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  let Cx := G.chiApp x (F.map₁ (𝟙 b))
  let E := G.map₂ (F.chiApp f (𝟙 b))
  exact A ≫ (BK ≫ (Cx ≫ E))

private lemma compDeltaTgt_eq_expanded
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).deltaTgt f =
      deltaCompTgtExpanded F G f := by
  simp only [TrihomData.deltaTgt, deltaCompTgtExpanded,
    TrihomData.comp_map₁, TrihomData.comp_iotaApp,
    TrihomData.comp_chiApp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The composite target naturality transported to expanded target spellings. -/
private def deltaCompTgtExpandedNat
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    K.map₂ u ≫ deltaCompTgtExpanded F G f' ≅
      deltaCompTgtExpanded F G f ≫ K.map₂ (u ▷ₜ 𝟙 b) := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := deltaTgtNatIsoData K u
  let Y := K.map₂ u ≫ K.deltaTgt f'
  let Y' := K.map₂ u ≫ deltaCompTgtExpanded F G f'
  let Z := K.deltaTgt f ≫ K.map₂ (u ▷ₜ 𝟙 b)
  let Z' := deltaCompTgtExpanded F G f ≫ K.map₂ (u ▷ₜ 𝟙 b)
  have hY : Y = Y' := by
    exact congrArg (fun z => K.map₂ u ≫ z)
      (compDeltaTgt_eq_expanded F G f')
  have hZ : Z = Z' := by
    exact congrArg (fun z => z ≫ K.map₂ (u ▷ₜ 𝟙 b))
      (compDeltaTgt_eq_expanded F G f)
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
  exact cast hType n

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCompTgtExpandedNat_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    HEq (deltaTgtNatIsoData K u) (deltaCompTgtExpandedNat F G u) := by
  dsimp only
  unfold deltaCompTgtExpandedNat
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := deltaTgtNatIsoData K u
  let Y := K.map₂ u ≫ K.deltaTgt f'
  let Y' := K.map₂ u ≫ deltaCompTgtExpanded F G f'
  let Z := K.deltaTgt f ≫ K.map₂ (u ▷ₜ 𝟙 b)
  let Z' := deltaCompTgtExpanded F G f ≫ K.map₂ (u ▷ₜ 𝟙 b)
  have hY : Y = Y' := by
    exact congrArg (fun z => K.map₂ u ≫ z)
      (compDeltaTgt_eq_expanded F G f')
  have hZ : Z = Z' := by
    exact congrArg (fun z => z ≫ K.map₂ (u ▷ₜ 𝟙 b))
      (compDeltaTgt_eq_expanded F G f)
  have hType : (Y ≅ Z) = (Y' ≅ Z') := by
    rw [hY, hZ]
  change HEq n (cast hType n)
  exact (cast_heq _ _).symm

set_option backward.isDefEq.respectTransparency false in
private lemma compDeltaTgtNat_hom_heq_expanded
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    HEq (K.deltaTgtNat u) (deltaCompTgtExpandedNat F G u).hom := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := deltaTgtNatIsoData K u
  have hData : n.hom = K.deltaTgtNat u :=
    deltaTgtNatIsoData_hom K u
  have hY :
      K.map₂ u ≫ K.deltaTgt f' =
        K.map₂ u ≫ deltaCompTgtExpanded F G f' :=
    congrArg (fun z => K.map₂ u ≫ z)
      (compDeltaTgt_eq_expanded F G f')
  have hZ :
      K.deltaTgt f ≫ K.map₂ (u ▷ₜ 𝟙 b) =
        deltaCompTgtExpanded F G f ≫ K.map₂ (u ▷ₜ 𝟙 b) :=
    congrArg (fun z => z ≫ K.map₂ (u ▷ₜ 𝟙 b))
      (compDeltaTgt_eq_expanded F G f)
  have hIsoHom : HEq n.hom (deltaCompTgtExpandedNat F G u).hom :=
    CategoryTheory.heq_iso_hom hY hZ
      (deltaCompTgtExpandedNat_heq F G u)
  exact (heq_of_eq hData.symm).trans hIsoHom

/-- Naturality of the expanded composite target, with every factor spelled
at the `G` level. -/
private def deltaCompTgtExpandedNatRaw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ deltaCompTgtExpanded F G f' ≅
      deltaCompTgtExpanded F G f ≫
        G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) := by
  let w := G.map₂ (F.map₂ u)
  let z := G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))
  let A₀ := rUnit₂Inv (G.map₁ (F.map₁ f))
  let A₁ := rUnit₂Inv (G.map₁ (F.map₁ f'))
  let BK₀ := G.map₁ (F.map₁ f) ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  let BK₁ := G.map₁ (F.map₁ f') ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  let CE₀ := G.chiApp (F.map₁ f) (F.map₁ (𝟙 b)) ≫
    G.map₂ (F.chiApp f (𝟙 b))
  let CE₁ := G.chiApp (F.map₁ f') (F.map₁ (𝟙 b)) ≫
    G.map₂ (F.chiApp f' (𝟙 b))
  let nI := (squareTensorRight (slideIota w)
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))).symm
  let nχ := Bicategory.twoFactorNaturalityIso
    (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b)))
    (G.mapSquare (F.chiNatWhiskerRight u (𝟙 b)))
  exact whiskerLeftIso w (α_ A₁ BK₁ CE₁).symm ≪≫
    Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso (rUnitInvNat w) nI) nχ ≪≫
    whiskerRightIso (α_ A₀ BK₀ CE₀) z

/-- The middle pasting of composite target naturality is the fully
`G`-spelled iota/χ pasting, up to its dependent endpoints. -/
private lemma deltaCompTgtMiddle_heq
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    let w := G.map₂ (F.map₂ u)
    let nI := (squareTensorRight (slideIota w)
      (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))).symm
    let nχ := Bicategory.twoFactorNaturalityIso
      (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b)))
      (G.mapSquare (F.chiNatWhiskerRight u (𝟙 b)))
    HEq
      (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso
          (rUnitInvNat (K.map₂ u)) (K.iotaInterchange (K.map₂ u)))
        (K.chiNatWhiskerRight u (𝟙 b)))
      (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso (rUnitInvNat w) nI) nχ) := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let w := G.map₂ (F.map₂ u)
  let nI := (squareTensorRight (slideIota w)
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))).symm
  let nχ := Bicategory.twoFactorNaturalityIso
    (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b)))
    (G.mapSquare (F.chiNatWhiskerRight u (𝟙 b)))
  have hIota : HEq
      (Bicategory.twoFactorNaturalityIso
        (rUnitInvNat (K.map₂ u)) (K.iotaInterchange (K.map₂ u)))
      (Bicategory.twoFactorNaturalityIso (rUnitInvNat w) nI) := by
    exact HEq.rfl
  have hChi : HEq (K.chiNatWhiskerRight u (𝟙 b)) nχ :=
    TrihomData.comp_chiNatWhiskerRight
      F.toTrihomData G.toTrihomData u (𝟙 b)
  have hX : K.map₂ u = w := rfl
  have hA' :
      rUnit₂Inv (K.map₁ f') ≫ (K.map₁ f' ◁ₜ K.iotaApp b) =
        rUnit₂Inv (G.map₁ (F.map₁ f')) ≫
          (G.map₁ (F.map₁ f') ◁ₜ
            (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))) := by
    simp only [K, TrihomData.comp_map₁, TrihomData.comp_iotaApp]
    rfl
  have hA :
      rUnit₂Inv (K.map₁ f) ≫ (K.map₁ f ◁ₜ K.iotaApp b) =
        rUnit₂Inv (G.map₁ (F.map₁ f)) ≫
          (G.map₁ (F.map₁ f) ◁ₜ
            (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))) := by
    simp only [K, TrihomData.comp_map₁, TrihomData.comp_iotaApp]
    rfl
  have hY :
      K.map₂ u ▷ₜ K.map₁ (𝟙 b) =
        G.map₂ (F.map₂ u) ▷ₜ G.map₁ (F.map₁ (𝟙 b)) := rfl
  have hB' :
      K.chiApp f' (𝟙 b) =
        G.chiApp (F.map₁ f') (F.map₁ (𝟙 b)) ≫
          G.map₂ (F.chiApp f' (𝟙 b)) :=
    TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f' (𝟙 b)
  have hB :
      K.chiApp f (𝟙 b) =
        G.chiApp (F.map₁ f) (F.map₁ (𝟙 b)) ≫
          G.map₂ (F.chiApp f (𝟙 b)) :=
    TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f (𝟙 b)
  have hZ :
      K.map₂ (u ▷ₜ 𝟙 b) =
        G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) := rfl
  exact Bicategory.twoFactorNaturalityIso_heq
    hX hA' hA hY hB' hB hZ hIota hChi

private theorem deltaIsoTrans_heq {C : Type*} [Category C]
    {X Y Z X' Y' Z' : C}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {i : X ≅ Y} {i' : X' ≅ Y'} (hi : HEq i i')
    {j : Y ≅ Z} {j' : Y' ≅ Z'} (hj : HEq j j') :
    HEq (i ≪≫ j) (i' ≪≫ j') := by
  subst hX
  subst hY
  subst hZ
  cases hi
  cases hj
  rfl

/-- The full composite target naturality Iso is the raw `G`-spelled Iso. -/
private lemma deltaCompTgtNatIso_heq_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    HEq (deltaTgtNatIsoData K u) (deltaCompTgtExpandedNatRaw F G u) := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let w := G.map₂ (F.map₂ u)
  let z := G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))
  let A₀ := rUnit₂Inv (G.map₁ (F.map₁ f))
  let A₁ := rUnit₂Inv (G.map₁ (F.map₁ f'))
  let BK₀ := G.map₁ (F.map₁ f) ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  let BK₁ := G.map₁ (F.map₁ f') ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  let CE₀ := G.chiApp (F.map₁ f) (F.map₁ (𝟙 b)) ≫
    G.map₂ (F.chiApp f (𝟙 b))
  let CE₁ := G.chiApp (F.map₁ f') (F.map₁ (𝟙 b)) ≫
    G.map₂ (F.chiApp f' (𝟙 b))
  let nI := (squareTensorRight (slideIota w)
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))).symm
  let nχ := Bicategory.twoFactorNaturalityIso
    (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b)))
    (G.mapSquare (F.chiNatWhiskerRight u (𝟙 b)))
  let leftK := whiskerLeftIso (K.map₂ u)
    (α_ (rUnit₂Inv (K.map₁ f'))
      (K.map₁ f' ◁ₜ K.iotaApp b) (K.chiApp f' (𝟙 b))).symm
  let leftRaw := whiskerLeftIso w (α_ A₁ BK₁ CE₁).symm
  let middleK := Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso
      (rUnitInvNat (K.map₂ u)) (K.iotaInterchange (K.map₂ u)))
    (K.chiNatWhiskerRight u (𝟙 b))
  let middleRaw := Bicategory.twoFactorNaturalityIso
    (Bicategory.twoFactorNaturalityIso (rUnitInvNat w) nI) nχ
  let rightK := whiskerRightIso
    (α_ (rUnit₂Inv (K.map₁ f))
      (K.map₁ f ◁ₜ K.iotaApp b) (K.chiApp f (𝟙 b)))
    (K.map₂ (u ▷ₜ 𝟙 b))
  let rightRaw := whiskerRightIso (α_ A₀ BK₀ CE₀) z
  have hLeft : HEq leftK leftRaw := by
    dsimp only [leftK, leftRaw, K, w, A₁, BK₁, CE₁]
    simp only [TrihomData.comp_map₁, TrihomData.comp_map₂]
    rw! (castMode := .all)
      [TrihomData.comp_iotaApp F.toTrihomData G.toTrihomData b,
        TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f' (𝟙 b)]
    exact HEq.rfl
  have hMiddle : HEq middleK middleRaw := by
    simpa only [middleK, middleRaw, K, w, nI, nχ] using
      (deltaCompTgtMiddle_heq F G u)
  have hRight : HEq rightK rightRaw := by
    dsimp only [rightK, rightRaw, K, z, A₀, BK₀, CE₀]
    simp only [TrihomData.comp_map₁, TrihomData.comp_map₂]
    rw! (castMode := .all)
      [TrihomData.comp_iotaApp F.toTrihomData G.toTrihomData b,
        TrihomData.comp_chiApp F.toTrihomData G.toTrihomData f (𝟙 b)]
    exact HEq.rfl
  have hXtrans :
      K.map₂ u ≫
          (rUnit₂Inv (K.map₁ f') ≫
            ((K.map₁ f' ◁ₜ K.iotaApp b) ≫ K.chiApp f' (𝟙 b))) =
        w ≫ (A₁ ≫ (BK₁ ≫ CE₁)) := by
    dsimp only [K, w, A₁, BK₁, CE₁]
    simp only [TrihomData.comp_map₁, TrihomData.comp_map₂,
      TrihomData.comp_iotaApp, TrihomData.comp_chiApp]
    rfl
  have hYinner :
      K.map₂ u ≫
          ((rUnit₂Inv (K.map₁ f') ≫
            (K.map₁ f' ◁ₜ K.iotaApp b)) ≫ K.chiApp f' (𝟙 b)) =
        w ≫ ((A₁ ≫ BK₁) ≫ CE₁) := by
    dsimp only [K, w, A₁, BK₁, CE₁]
    simp only [TrihomData.comp_map₁, TrihomData.comp_map₂,
      TrihomData.comp_iotaApp, TrihomData.comp_chiApp]
    rfl
  have hYouter :
      (((rUnit₂Inv (K.map₁ f) ≫
          (K.map₁ f ◁ₜ K.iotaApp b)) ≫ K.chiApp f (𝟙 b)) ≫
          K.map₂ (u ▷ₜ 𝟙 b)) =
        (((A₀ ≫ BK₀) ≫ CE₀) ≫ z) := by
    dsimp only [K, z, A₀, BK₀, CE₀]
    simp only [TrihomData.comp_map₁, TrihomData.comp_map₂,
      TrihomData.comp_iotaApp, TrihomData.comp_chiApp]
    rfl
  have hZouter :
      (rUnit₂Inv (K.map₁ f) ≫
          ((K.map₁ f ◁ₜ K.iotaApp b) ≫ K.chiApp f (𝟙 b))) ≫
          K.map₂ (u ▷ₜ 𝟙 b) =
        (A₀ ≫ (BK₀ ≫ CE₀)) ≫ z := by
    dsimp only [K, z, A₀, BK₀, CE₀]
    simp only [TrihomData.comp_map₁, TrihomData.comp_map₂,
      TrihomData.comp_iotaApp, TrihomData.comp_chiApp]
    rfl
  have hMidRight :
      HEq (middleK ≪≫ rightK) (middleRaw ≪≫ rightRaw) :=
    deltaIsoTrans_heq hYinner hYouter hZouter hMiddle hRight
  have hAll :
      HEq (leftK ≪≫ (middleK ≪≫ rightK))
        (leftRaw ≪≫ (middleRaw ≪≫ rightRaw)) :=
    deltaIsoTrans_heq hXtrans hYinner hZouter hLeft hMidRight
  simpa only [deltaTgtNatIsoData, deltaCompTgtExpandedNatRaw,
    TrihomData.deltaTgt, deltaCompTgtExpanded,
    K, w, z, A₀, A₁, BK₀, BK₁, CE₀, CE₁, nI, nχ,
    leftK, leftRaw, middleK, middleRaw, rightK, rightRaw] using hAll

private lemma compDeltaTgtNat_hom_heq_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    HEq (K.deltaTgtNat u) (deltaCompTgtExpandedNatRaw F G u).hom := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := deltaTgtNatIsoData K u
  have hData : n.hom = K.deltaTgtNat u :=
    deltaTgtNatIsoData_hom K u
  have hY :
      K.map₂ u ≫ K.deltaTgt f' =
        G.map₂ (F.map₂ u) ≫ deltaCompTgtExpanded F G f' := by
    dsimp only [K]
    simp only [TrihomData.comp_map₂]
    rw [compDeltaTgt_eq_expanded F G f']
    rfl
  have hZ :
      K.deltaTgt f ≫ K.map₂ (u ▷ₜ 𝟙 b) =
        deltaCompTgtExpanded F G f ≫
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) := by
    dsimp only [K]
    simp only [TrihomData.comp_map₂]
    rw [compDeltaTgt_eq_expanded F G f]
    rfl
  have hIsoHom : HEq n.hom (deltaCompTgtExpandedNatRaw F G u).hom :=
    CategoryTheory.heq_iso_hom hY hZ
      (deltaCompTgtNatIso_heq_raw F G u)
  exact (heq_of_eq hData.symm).trans hIsoHom

/-- The seven cast-free collapse stages used by the public composite
`compDelta`, ending at the expanded composite target. -/
private def deltaCollapseRaw (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.deltaTgt (F.map₁ f) ≫ deltaTail F G f ≅
      deltaCompTgtExpanded F G f := by
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
  let C := G.chiApp x (𝟙 (F.obj b))
  let D := G.map₂ (x ◁ₜ F.iotaApp b)
  let E := G.map₂ (F.chiApp f (𝟙 b))
  let Bx := G.map₁ x ◁ₜ G.map₂ (F.iotaApp b)
  let Cx := G.chiApp x (F.map₁ (𝟙 b))
  let BK := G.map₁ x ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  dsimp only [deltaTail, TrihomData.deltaTgt]
  exact calc
    _ ≅ A ≫ B ≫ C ≫ D ≫ E := bicategoricalIso _ _
    _ ≅ A ≫ B ≫ ((C ≫ D) ≫ E) :=
      whiskerLeftIso A (whiskerLeftIso B (α_ C D E).symm)
    _ ≅ A ≫ B ≫ ((Bx ≫ Cx) ≫ E) :=
      whiskerLeftIso A
        (whiskerLeftIso B
          (whiskerRightIso
            (G.chiNatWhiskerLeft x (F.iotaApp b)).symm E))
    _ ≅ A ≫ B ≫ (Bx ≫ (Cx ≫ E)) :=
      whiskerLeftIso A (whiskerLeftIso B (α_ Bx Cx E))
    _ ≅ A ≫ ((B ≫ Bx) ≫ (Cx ≫ E)) :=
      whiskerLeftIso A (α_ B Bx (Cx ≫ E)).symm
    _ ≅ A ≫ (BK ≫ (Cx ≫ E)) :=
      whiskerLeftIso A
        (whiskerRightIso
          (whiskerLeftComp (G.map₁ x) (G.iotaApp (F.obj b))
            (G.map₂ (F.iotaApp b))).symm
          (Cx ≫ E))
    _ ≅ A ≫ BK ≫ Cx ≫ E := bicategoricalIso _ _
    _ ≅ deltaCompTgtExpanded F G f := by
      dsimp only [deltaCompTgtExpanded, A, BK, Cx, E, x]
      exact Iso.refl _

/-- The raw collapse transported to the public composite target. -/
private def deltaCollapse (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.deltaTgt (F.map₁ f) ≫ deltaTail F G f ≅
      (TrihomData.comp F.toTrihomData G.toTrihomData).deltaTgt f := by
  rw [compDeltaTgt_eq_expanded F G f]
  exact deltaCollapseRaw F G f

private lemma deltaCollapse_heq_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    HEq (deltaCollapse F G f) (deltaCollapseRaw F G f) := by
  unfold deltaCollapse
  let n := deltaCollapseRaw F G f
  let Y := G.deltaTgt (F.map₁ f) ≫ deltaTail F G f
  let Z := deltaCompTgtExpanded F G f
  let Z' := (TrihomData.comp F.toTrihomData G.toTrihomData).deltaTgt f
  have hZ : Z = Z' := (compDeltaTgt_eq_expanded F G f).symm
  have hType : (Y ≅ Z) = (Y ≅ Z') := by
    rw [hZ]
  change HEq (cast hType n) n
  exact cast_heq _ _

private lemma deltaCollapse_hom_heq_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    HEq (deltaCollapse F G f).hom (deltaCollapseRaw F G f).hom := by
  exact CategoryTheory.heq_iso_hom rfl
    (compDeltaTgt_eq_expanded F G f)
    (deltaCollapse_heq_raw F G f)

private lemma deltaCollapse_s3_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.chiNatWhiskerLeft (F.map₁ f) (F.iotaApp b) =
      whiskerRightIso
        (comp'.map₂Iso (((G.mapId₂ (F.map₁ f)).symm.prod
          (Iso.refl (G.map₂ (F.iotaApp b)))))) _ ≪≫
        G.chiNat (𝟙 (F.map₁ f)) (F.iotaApp b) := by
  rfl

private def deltaCollapse_s3_unitSlide
    (F : TrihomCells S T) (G : TrihomCells T U) (b : S) :
    𝟙 (G.map₁ (𝟙 (F.obj b))) ≫ G.map₂ (F.iotaApp b) ≅
      G.map₂ (F.iotaApp b) ≫ 𝟙 (G.map₁ (F.map₁ (𝟙 b))) :=
  (λ_ (G.map₂ (F.iotaApp b))) ≪≫
    (ρ_ (G.map₂ (F.iotaApp b))).symm

private def deltaCollapse_s3_bx
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₂ (F.map₂ u) ▷ₜ G.map₁ (𝟙 (F.obj b))) ≫
        (G.map₁ (F.map₁ f') ◁ₜ G.map₂ (F.iotaApp b)) ≅
      (G.map₁ (F.map₁ f) ◁ₜ G.map₂ (F.iotaApp b)) ≫
        (G.map₂ (F.map₂ u) ▷ₜ G.map₁ (F.map₁ (𝟙 b))) :=
  squareTensorLeft (G.map₂ (F.map₂ u))
    (deltaCollapse_s3_unitSlide F G b)

private def deltaCollapse_s3_innerIso
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (G.map₂ (F.map₂ u) ▷ₜ G.map₁ (𝟙 (F.obj b))) ≫
        ((G.map₁ (F.map₁ f') ◁ₜ G.map₂ (F.iotaApp b)) ≫
          G.chiApp (F.map₁ f') (F.map₁ (𝟙 b))) ≅
      ((G.map₁ (F.map₁ f) ◁ₜ G.map₂ (F.iotaApp b)) ≫
        G.chiApp (F.map₁ f) (F.map₁ (𝟙 b))) ≫
          G.map₂ (F.map₂ u ▷ₜ F.map₁ (𝟙 b)) :=
  Bicategory.twoFactorNaturalityIso
    (deltaCollapse_s3_bx F G u)
    (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b)))

private def deltaCollapse_s3_inner
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (e : a ⟶ b) :
    G.chiApp (F.map₁ e) (𝟙 (F.obj b)) ≫
        G.map₂ (F.map₁ e ◁ₜ F.iotaApp b) ≅
      (G.map₁ (F.map₁ e) ◁ₜ G.map₂ (F.iotaApp b)) ≫
        G.chiApp (F.map₁ e) (F.map₁ (𝟙 b)) :=
  (G.chiNatWhiskerLeft (F.map₁ e) (F.iotaApp b)).symm

private lemma compChiNatWhiskerRight_hom_eq_raw
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c : S} {f f' : a ⟶ b} (u : f ⟶ f') (h : b ⟶ c) :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    let n := Bicategory.twoFactorNaturalityIso
      (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ h))
      (G.mapSquare (F.chiNatWhiskerRight u h))
    let Y := (G.map₂ (F.map₂ u) ▷ₜ G.map₁ (F.map₁ h)) ≫
      (G.chiApp (F.map₁ f') (F.map₁ h) ≫ G.map₂ (F.chiApp f' h))
    let Y' := (K.map₂ u ▷ₜ K.map₁ h) ≫ K.chiApp f' h
    let Z := (G.chiApp (F.map₁ f) (F.map₁ h) ≫
      G.map₂ (F.chiApp f h)) ≫ G.map₂ (F.map₂ (u ▷ₜ h))
    let Z' := K.chiApp f h ≫ K.map₂ (u ▷ₜ h)
    let eS : Y = Y' := by
      simp only [Y, Y', K, TrihomData.comp_chiApp,
        TrihomData.comp_map₁, TrihomData.comp_map₂]
      rfl
    let eT : Z = Z' := by
      simp only [Z, Z', K, TrihomData.comp_chiApp,
        TrihomData.comp_map₂]
      rfl
    (K.chiNatWhiskerRight u h).hom =
      eqToHom eS.symm ≫ n.hom ≫ eqToHom eT := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  let n := Bicategory.twoFactorNaturalityIso
    (G.chiNatWhiskerRight (F.map₂ u) (F.map₁ h))
    (G.mapSquare (F.chiNatWhiskerRight u h))
  let Y := (G.map₂ (F.map₂ u) ▷ₜ G.map₁ (F.map₁ h)) ≫
    (G.chiApp (F.map₁ f') (F.map₁ h) ≫ G.map₂ (F.chiApp f' h))
  let Y' := (K.map₂ u ▷ₜ K.map₁ h) ≫ K.chiApp f' h
  let Z := (G.chiApp (F.map₁ f) (F.map₁ h) ≫
    G.map₂ (F.chiApp f h)) ≫ G.map₂ (F.map₂ (u ▷ₜ h))
  let Z' := K.chiApp f h ≫ K.map₂ (u ▷ₜ h)
  let eS : Y = Y' := by
    simp only [Y, Y', K, TrihomData.comp_chiApp,
      TrihomData.comp_map₁, TrihomData.comp_map₂]
    rfl
  let eT : Z = Z' := by
    simp only [Z, Z', K, TrihomData.comp_chiApp,
      TrihomData.comp_map₂]
    rfl
  have hHom : HEq (K.chiNatWhiskerRight u h).hom n.hom :=
    CategoryTheory.heq_iso_hom eS.symm eT.symm
      (TrihomData.comp_chiNatWhiskerRight
        F.toTrihomData G.toTrihomData u h)
  exact (conj_eqToHom_iff_heq' _ _ eS.symm eT).mpr hHom

set_option backward.isDefEq.respectTransparency false in
private def deltaCollapseS3SourceRightCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
      (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
    (G.map₂ v ▷ₜ G.map₁ e₀) ≫
        (G.map₁ f₁ ◁ₜ G.map₂ ι) ≅
      (chiSrc G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map qR := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let Hf := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let eRf := Hf.mapComp v (𝟙 f₁) ≪≫
    whiskerLeftIso (Hf.map v) (Hf.mapId f₁)
  let eRi := Hi.mapComp (𝟙 e₀) ι ≪≫
    whiskerRightIso (Hi.mapId e₀) (Hi.map ι)
  exact
    (mU.mapComp
      (a := (Hf.obj f₀, Hi.obj e₀))
      (b := (Hf.obj f₁, Hi.obj e₀))
      (c := (Hf.obj f₁, Hi.obj e₁))
      (Hf.map v, 𝟙 (Hi.obj e₀))
      (𝟙 (Hf.obj f₁), Hi.map ι)).symm ≪≫
    (mU.map₂Iso (eRf.prod eRi)).symm

set_option backward.isDefEq.respectTransparency false in
private def deltaCollapseS3SourceLeftCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
      (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
    (G.map₁ f₀ ◁ₜ G.map₂ ι) ≫
        (G.map₂ v ▷ₜ G.map₁ e₁) ≅
      (chiSrc G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map qL := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let e₁ := F.map₁ (𝟙 b)
  let Hf := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let eLf := Hf.mapComp (𝟙 f₀) v ≪≫
    whiskerRightIso (Hf.mapId f₀) (Hf.map v)
  let eLi := Hi.mapComp ι (𝟙 e₁) ≪≫
    whiskerLeftIso (Hi.map ι) (Hi.mapId e₁)
  exact
    (mU.mapComp
      (a := (Hf.obj f₀, Hi.obj (𝟙 (F.obj b))))
      (b := (Hf.obj f₀, Hi.obj e₁))
      (c := (Hf.obj (F.map₁ f'), Hi.obj e₁))
      (𝟙 (Hf.obj f₀), Hi.map ι)
      (Hf.map v, 𝟙 (Hi.obj e₁))).symm ≪≫
    (mU.map₂Iso (eLf.prod eLi)).symm

set_option backward.isDefEq.respectTransparency false in
private def deltaCollapseS3TargetRightCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
      (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
    (chiTgt G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map qR ≅
      G.map₂ (v ▷ₜ e₀) ≫ G.map₂ (f₁ ◁ₜ ι) := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj b)
  let H := G.homPf (F.obj a) (F.obj b)
  exact
    H.map₂Iso (mT.mapComp
      (a := (f₀, e₀)) (b := (f₁, e₀)) (c := (f₁, e₁))
      (v, 𝟙 e₀) (𝟙 f₁, ι)) ≪≫
      H.mapComp (v ▷ₜ e₀) (f₁ ◁ₜ ι)

set_option backward.isDefEq.respectTransparency false in
private def deltaCollapseS3TargetLeftCompare
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
      (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
    (chiTgt G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map qL ≅
      G.map₂ (f₀ ◁ₜ ι) ≫ G.map₂ (v ▷ₜ e₁) := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj b)
  let H := G.homPf (F.obj a) (F.obj b)
  exact
    H.map₂Iso (mT.mapComp
      (a := (f₀, e₀)) (b := (f₀, e₁)) (c := (f₁, e₁))
      (𝟙 f₀, ι) (v, 𝟙 e₁)) ≪≫
      H.mapComp (f₀ ◁ₜ ι) (v ▷ₜ e₁)

private lemma deltaCollapseS3_source_pair
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let Hf := G.homPf (F.obj a) (F.obj b)
    let Hi := G.homPf (F.obj b) (F.obj b)
    let eRf := Hf.mapComp v (𝟙 f₁) ≪≫
      whiskerLeftIso (Hf.map v) (Hf.mapId f₁)
    let eRi := Hi.mapComp (𝟙 e₀) ι ≪≫
      whiskerRightIso (Hi.mapId e₀) (Hi.map ι)
    let eLf := Hf.mapComp (𝟙 f₀) v ≪≫
      whiskerRightIso (Hf.mapId f₀) (Hf.map v)
    let eLi := Hi.mapComp ι (𝟙 e₁) ≪≫
      whiskerLeftIso (Hi.map ι) (Hi.mapId e₁)
    let eR := eRf.prod eRi
    let eL := eLf.prod eLi
    let βG := (Hf.map₂ (slideIota v).symm.hom,
      Hi.map₂ (slideIota ι).hom)
    let σ := ((ρ_ (Hf.map v)) ≪≫ (λ_ (Hf.map v)).symm).prod
      (deltaCollapse_s3_unitSlide F G b)
    σ.hom = eR.inv ≫ βG ≫ eL.hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let Hf := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let eRf := Hf.mapComp v (𝟙 f₁) ≪≫
    whiskerLeftIso (Hf.map v) (Hf.mapId f₁)
  let eRi := Hi.mapComp (𝟙 e₀) ι ≪≫
    whiskerRightIso (Hi.mapId e₀) (Hi.map ι)
  let eLf := Hf.mapComp (𝟙 f₀) v ≪≫
    whiskerRightIso (Hf.mapId f₀) (Hf.map v)
  let eLi := Hi.mapComp ι (𝟙 e₁) ≪≫
    whiskerLeftIso (Hi.map ι) (Hi.mapId e₁)
  let eR := eRf.prod eRi
  let eL := eLf.prod eLi
  let βG := (Hf.map₂ (slideIota v).symm.hom,
    Hi.map₂ (slideIota ι).hom)
  let σ := ((ρ_ (Hf.map v)) ≪≫ (λ_ (Hf.map v)).symm).prod
    (deltaCollapse_s3_unitSlide F G b)
  apply Prod.ext
  · dsimp only [σ, eR, eL, βG, eRf, eLf,
      v, f₀, f₁, Hf, deltaCollapse_s3_unitSlide]
    simp only [Iso.prod_hom, Iso.prod_inv, prod_comp,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Category.assoc]
    rw [(G.homPf (F.obj a) (F.obj b)).whiskerLeft_mapId_inv
      (F.map₂ u)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    dsimp only [slideIota, Iso.trans_inv, Iso.symm_inv]
    rw [(G.homPf (F.obj a) (F.obj b)).map₂_comp]
    simp only [Category.assoc]
    rw [← (G.homPf (F.obj a) (F.obj b)).map₂_comp_assoc
      (ρ_ (F.map₂ u)).inv (ρ_ (F.map₂ u)).hom]
    simp only [Iso.inv_hom_id, PrelaxFunctor.map₂_id,
      Category.id_comp]
    rw [(G.homPf (F.obj a) (F.obj b)).map₂_leftUnitor_inv]
    dsimp only [Pseudofunctor.leftUnitorRHS, Iso.trans_inv,
      Bicategory.whiskerRightIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerRightIso_hom]
    simp only [Iso.inv_hom_id, Category.comp_id]
  · dsimp only [σ, eR, eL, βG, eRi, eLi,
      ι, e₀, e₁, Hi, deltaCollapse_s3_unitSlide]
    simp only [Iso.prod_hom, Iso.prod_inv, prod_comp,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
      Category.assoc]
    rw [(G.homPf (F.obj b) (F.obj b)).whiskerRight_mapId_inv
      (F.iotaApp b)]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    dsimp only [slideIota, Iso.trans_hom, Iso.symm_hom]
    rw [(G.homPf (F.obj b) (F.obj b)).map₂_comp]
    simp only [Category.assoc]
    rw [← (G.homPf (F.obj b) (F.obj b)).map₂_comp_assoc
      (λ_ (F.iotaApp b)).inv (λ_ (F.iotaApp b)).hom]
    simp only [Iso.inv_hom_id, PrelaxFunctor.map₂_id,
      Category.id_comp]
    rw [(G.homPf (F.obj b) (F.obj b)).map₂_rightUnitor_inv]
    dsimp only [Pseudofunctor.rightUnitorRHS, Iso.trans_inv,
      Bicategory.whiskerLeftIso_inv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeftIso_hom]
    simp only [Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCollapseS3_source_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
      (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
    let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
      (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
    let βRL : qR ⟶ qL :=
      ((slideIota v).symm.hom, (slideIota ι).hom)
    (deltaCollapse_s3_bx F G u).hom ≫
        (deltaCollapseS3SourceLeftCompare F G u).hom =
      (deltaCollapseS3SourceRightCompare F G u).hom ≫
        (chiSrc G.obj G.homPf
          (F.obj a) (F.obj b) (F.obj b)).map₂ βRL := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
    (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
  let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
    (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
  let βRL : qR ⟶ qL :=
    ((slideIota v).symm.hom, (slideIota ι).hom)
  let Hf := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let eRf := Hf.mapComp v (𝟙 f₁) ≪≫
    whiskerLeftIso (Hf.map v) (Hf.mapId f₁)
  let eRi := Hi.mapComp (𝟙 e₀) ι ≪≫
    whiskerRightIso (Hi.mapId e₀) (Hi.map ι)
  let eLf := Hf.mapComp (𝟙 f₀) v ≪≫
    whiskerRightIso (Hf.mapId f₀) (Hf.map v)
  let eLi := Hi.mapComp ι (𝟙 e₁) ≪≫
    whiskerLeftIso (Hi.map ι) (Hi.mapId e₁)
  let eR := eRf.prod eRi
  let eL := eLf.prod eLi
  let βG := (Hf.map₂ (slideIota v).symm.hom,
    Hi.map₂ (slideIota ι).hom)
  let σ := ((ρ_ (Hf.map v)) ≪≫ (λ_ (Hf.map v)).symm).prod
    (deltaCollapse_s3_unitSlide F G b)
  have hPair : σ.hom = eR.inv ≫ βG ≫ eL.hom :=
    deltaCollapseS3_source_pair F G u
  let X :
      (Hf.obj f₀, Hi.obj e₀) ⟶ (Hf.obj f₁, Hi.obj e₁) :=
    (Hf.map v ≫ 𝟙 (Hf.obj f₁),
      𝟙 (Hi.obj e₀) ≫ Hi.map ι)
  let Y :
      (Hf.obj f₀, Hi.obj e₀) ⟶ (Hf.obj f₁, Hi.obj e₁) :=
    (𝟙 (Hf.obj f₀) ≫ Hf.map v,
      Hi.map ι ≫ 𝟙 (Hi.obj e₁))
  have hMapped := congrArg (fun z : X ⟶ Y => mU.map₂ z) hPair
  let cR := mU.mapComp
    (a := (Hf.obj f₀, Hi.obj e₀))
    (b := (Hf.obj f₁, Hi.obj e₀))
    (c := (Hf.obj f₁, Hi.obj e₁))
    (Hf.map v, 𝟙 (Hi.obj e₀))
    (𝟙 (Hf.obj f₁), Hi.map ι)
  let cL := mU.mapComp
    (a := (Hf.obj f₀, Hi.obj e₀))
    (b := (Hf.obj f₀, Hi.obj e₁))
    (c := (Hf.obj f₁, Hi.obj e₁))
    (𝟙 (Hf.obj f₀), Hi.map ι)
    (Hf.map v, 𝟙 (Hi.obj e₁))
  let R :
      (Hf.obj f₀, Hi.obj e₀) ⟶ (Hf.obj f₁, Hi.obj e₁) :=
    (Hf.map (𝟙 f₀ ≫ v), Hi.map (ι ≫ 𝟙 e₁))
  have hEL := congrArg (fun z : R ⟶ R => mU.map₂ z) eL.hom_inv_id
  rw [mU.map₂_comp] at hEL
  rw [mU.map₂_id R] at hEL
  have hCtx := congrArg
    (fun z => cR.inv ≫ z ≫ mU.map₂ eL.inv) hMapped
  rw [mU.map₂_comp] at hCtx
  rw [mU.map₂_comp] at hCtx
  simp only [Category.assoc] at hCtx
  rw [hEL] at hCtx
  have hβ :
      (chiSrc G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map₂ βRL =
        mU.map₂ βG := by
    rfl
  rw [hβ]
  dsimp only [deltaCollapse_s3_bx, deltaCollapse_s3_unitSlide,
    deltaCollapseS3SourceLeftCompare,
    deltaCollapseS3SourceRightCompare]
  simp only [squareTensorLeft, Iso.trans_hom, Iso.symm_hom,
    Iso.prod_hom, prod_Hom, Pseudofunctor.map₂Iso_hom',
    PrelaxFunctor.map₂Iso_inv, Category.assoc, _root_.id]
  rw [Iso.hom_inv_id_assoc]
  simpa only [v, ι, f₀, f₁, e₀, e₁, qR, qL, βRL,
    Hf, Hi, mU, eRf, eRi, eLf, eLi, eR, eL, βG, σ,
    X, Y, cR, cL, R, deltaCollapse_s3_unitSlide,
    Iso.trans_hom, Iso.symm_hom, Iso.prod_hom, prod_Hom,
    Category.assoc, Category.comp_id] using hCtx

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCollapseS3_target_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
      (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
    let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
      (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
    let βRL : qR ⟶ qL :=
      ((slideIota v).symm.hom, (slideIota ι).hom)
    (deltaCollapseS3TargetRightCompare F G u).hom ≫
        (G.mapSquare (F.iotaInterchange v)).hom =
      (chiTgt G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map₂ βRL ≫
        (deltaCollapseS3TargetLeftCompare F G u).hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
    (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
  let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
    (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
  let βRL : qR ⟶ qL :=
    ((slideIota v).symm.hom, (slideIota ι).hom)
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj b)
  let H := G.homPf (F.obj a) (F.obj b)
  let cR := mT.mapComp
    (a := (f₀, e₀)) (b := (f₁, e₀)) (c := (f₁, e₁))
    (v, 𝟙 e₀) (𝟙 f₁, ι)
  let cL := mT.mapComp
    (a := (f₀, e₀)) (b := (f₀, e₁)) (c := (f₁, e₁))
    (𝟙 f₀, ι) (v, 𝟙 e₁)
  have hInner :
      cR.hom ≫ (F.iotaInterchange v).hom =
        mT.map₂ βRL ≫ cL.hom := by
    let eMid := (slideIota v).prod
      ((ρ_ ι) ≪≫ (λ_ ι).symm)
    dsimp only [cR, cL, βRL, qR, qL, v, ι, f₀, f₁, e₀, e₁,
      TrihomData.iotaInterchange, squareTensorRight]
    simp only [Iso.trans_inv, Iso.symm_hom, Category.assoc]
    change
      cR.hom ≫ cR.inv ≫ (mT.map₂Iso eMid).inv ≫ cL.hom =
        mT.map₂ βRL ≫ cL.hom
    rw [Iso.hom_inv_id_assoc]
    have hMid : (mT.map₂Iso eMid).inv = mT.map₂ βRL := by
      rfl
    rw [hMid]
  have hMapped := congrArg (fun z => H.map₂ z) hInner
  rw [H.map₂_comp] at hMapped
  rw [H.map₂_comp] at hMapped
  let tail := H.mapComp (f₀ ◁ₜ ι) (v ▷ₜ e₁)
  have hCtx := congrArg (fun z => z ≫ tail.hom) hMapped
  simp only [Category.assoc] at hCtx
  have hβ :
      (chiTgt G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map₂ βRL =
        H.map₂ (mT.map₂ βRL) := by
    rfl
  rw [hβ]
  dsimp only [deltaCollapseS3TargetRightCompare,
    deltaCollapseS3TargetLeftCompare,
    TrihomData.iotaInterchange, TrihomData.mapSquare,
    Pseudofunctor.mapSquare]
  simp only [Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', Category.assoc,
    Iso.hom_inv_id_assoc, _root_.id]
  simpa only [v, ι, f₀, f₁, e₀, e₁, qR, qL, βRL,
    mT, H, cR, cL, tail, chiTgt, TrihomData.iotaInterchange,
    squareTensorRight, Iso.symm_hom, Pseudofunctor.comp_map',
    Category.assoc] using hCtx

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCollapseS3_qR_source_split
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let x : (f₀, e₀) ⟶ (f₁, e₀) := (v, 𝟙 e₀)
    let y : (f₁, e₀) ⟶ (f₁, e₁) := (𝟙 f₁, ι)
    let Hf := G.homPf (F.obj a) (F.obj b)
    let Hi := G.homPf (F.obj b) (F.obj b)
    let mU := TricategoryStruct.comp'
      (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
      (c := G.obj (F.obj b))
    let kX : mU.map (Hf.map v, 𝟙 (Hi.obj e₀)) ≅
        mU.map (Hf.map v, Hi.map (𝟙 e₀)) :=
      mU.map₂Iso
        (a := (Hf.obj f₀, Hi.obj e₀))
        (b := (Hf.obj f₁, Hi.obj e₀))
        ((Iso.refl (Hf.map v)).prod (Hi.mapId e₀).symm)
    let kY : mU.map (𝟙 (Hf.obj f₁), Hi.map ι) ≅
        mU.map (Hf.map (𝟙 f₁), Hi.map ι) :=
      mU.map₂Iso
        (a := (Hf.obj f₁, Hi.obj e₀))
        (b := (Hf.obj f₁, Hi.obj e₁))
        ((Hf.mapId f₁).symm.prod (Iso.refl (Hi.map ι)))
    (deltaCollapseS3SourceRightCompare F G u).hom ≫
        ((chiSrc G.obj G.homPf
          (F.obj a) (F.obj b) (F.obj b)).mapComp x y).hom =
      (Bicategory.twoFactorComparisonIso kX kY).hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let Hf := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let P := Pseudofunctor.prodMap Hf Hi
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let x : (f₀, e₀) ⟶ (f₁, e₀) := (v, 𝟙 e₀)
  let y : (f₁, e₀) ⟶ (f₁, e₁) := (𝟙 f₁, ι)
  let fU : (Hf.obj f₀, Hi.obj e₀) ⟶
      (Hf.obj f₁, Hi.obj e₀) := (Hf.map v, 𝟙 (Hi.obj e₀))
  let gU : (Hf.obj f₁, Hi.obj e₀) ⟶
      (Hf.obj f₁, Hi.obj e₁) := (𝟙 (Hf.obj f₁), Hi.map ι)
  let fP : (Hf.obj f₀, Hi.obj e₀) ⟶
      (Hf.obj f₁, Hi.obj e₀) := (Hf.map v, Hi.map (𝟙 e₀))
  let gP : (Hf.obj f₁, Hi.obj e₀) ⟶
      (Hf.obj f₁, Hi.obj e₁) := (Hf.map (𝟙 f₁), Hi.map ι)
  let zX : fU ⟶ fP := (𝟙 (Hf.map v), (Hi.mapId e₀).inv)
  let zY : gU ⟶ gP := ((Hf.mapId f₁).inv, 𝟙 (Hi.map ι))
  let kX : mU.map fU ≅ mU.map fP :=
    mU.map₂Iso
      (a := (Hf.obj f₀, Hi.obj e₀))
      (b := (Hf.obj f₁, Hi.obj e₀))
      ((Iso.refl (Hf.map v)).prod (Hi.mapId e₀).symm)
  let kY : mU.map gU ≅ mU.map gP :=
    mU.map₂Iso
      (a := (Hf.obj f₁, Hi.obj e₀))
      (b := (Hf.obj f₁, Hi.obj e₁))
      ((Hf.mapId f₁).symm.prod (Iso.refl (Hi.map ι)))
  let eRf := Hf.mapComp v (𝟙 f₁) ≪≫
    whiskerLeftIso (Hf.map v) (Hf.mapId f₁)
  let eRi := Hi.mapComp (𝟙 e₀) ι ≪≫
    whiskerRightIso (Hi.mapId e₀) (Hi.map ι)
  let eR := eRf.prod eRi
  let cU := mU.mapComp fU gU
  let cM := mU.mapComp fP gU
  let cP := mU.mapComp fP gP
  let pComp := P.mapComp x y
  have hRhsFst :
      ((zX ▷ gU) ≫ (fP ◁ zY)).1 =
        Hf.map v ◁ (Hf.mapId f₁).inv := by
    dsimp [zX, zY, fU, gU, fP]
    simp
  have hRhsSnd :
      ((zX ▷ gU) ≫ (fP ◁ zY)).2 =
        (Hi.mapId e₀).inv ▷ Hi.map ι := by
    dsimp [zX, zY, fU, gU, fP]
    simp
  have hProd :
      eR.inv ≫ pComp.hom =
        (zX ▷ gU) ≫ (fP ◁ zY) := by
    apply Prod.ext
    · dsimp only [eR, eRf, eRi, pComp, P, zX, zY,
        fU, gU, fP, gP, x, y]
      simp only [Pseudofunctor.prodMap_mapComp_hom,
        Iso.prod_inv, Iso.trans_inv, prod_comp,
        Bicategory.whiskerLeftIso_inv]
      rw [hRhsFst]
      change
        ((Hf.map v ◁ (Hf.mapId f₁).inv) ≫
            (Hf.mapComp v (𝟙 f₁)).inv) ≫
            (Hf.mapComp v (𝟙 f₁)).hom =
          Hf.map v ◁ (Hf.mapId f₁).inv
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · dsimp only [eR, eRf, eRi, pComp, P, zX, zY,
        fU, gU, fP, gP, x, y]
      simp only [Pseudofunctor.prodMap_mapComp_hom,
        Iso.prod_inv, Iso.trans_inv, prod_comp,
        Bicategory.whiskerRightIso_inv]
      rw [hRhsSnd]
      change
        (((Hi.mapId e₀).inv ▷ Hi.map ι) ≫
            (Hi.mapComp (𝟙 e₀) ι).inv) ≫
            (Hi.mapComp (𝟙 e₀) ι).hom =
          (Hi.mapId e₀).inv ▷ Hi.map ι
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let A := fU ≫ gU
  let B := fP ≫ gP
  have hMapped := congrArg (fun t : A ⟶ B => mU.map₂ t) hProd
  rw [mU.map₂_comp, mU.map₂_comp] at hMapped
  have hNX := mU.toOplax.mapComp_naturality_left zX gU
  have hNY := mU.toOplax.mapComp_naturality_right fP zY
  change mU.map₂ (zX ▷ gU) ≫ cM.hom =
    cU.hom ≫ (mU.map₂ zX ▷ mU.map gU) at hNX
  change mU.map₂ (fP ◁ zY) ≫ cP.hom =
    cM.hom ≫ (mU.map fP ◁ mU.map₂ zY) at hNY
  have hNX' :
      cU.inv ≫ mU.map₂ (zX ▷ gU) ≫ cM.hom =
        mU.map₂ zX ▷ mU.map gU := by
    calc
      _ = cU.inv ≫ (mU.map₂ (zX ▷ gU) ≫ cM.hom) := rfl
      _ = cU.inv ≫
          (cU.hom ≫ (mU.map₂ zX ▷ mU.map gU)) := by rw [hNX]
      _ = _ := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hNY' :
      cM.inv ≫ mU.map₂ (fP ◁ zY) ≫ cP.hom =
        mU.map fP ◁ mU.map₂ zY := by
    calc
      _ = cM.inv ≫ (mU.map₂ (fP ◁ zY) ≫ cP.hom) := rfl
      _ = cM.inv ≫
          (cM.hom ≫ (mU.map fP ◁ mU.map₂ zY)) := by rw [hNY]
      _ = _ := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hNat :
      cU.inv ≫ mU.map₂ (zX ▷ gU) ≫
          mU.map₂ (fP ◁ zY) ≫ cP.hom =
        (mU.map₂ zX ▷ mU.map gU) ≫
          (mU.map fP ◁ mU.map₂ zY) := by
    calc
      _ = (cU.inv ≫ mU.map₂ (zX ▷ gU) ≫ cM.hom) ≫
          (cM.inv ≫ mU.map₂ (fP ◁ zY) ≫ cP.hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [hNX', hNY']
  have hCtx := congrArg (fun t => cU.inv ≫ t ≫ cP.hom) hMapped
  simp only [Category.assoc] at hCtx
  have hAll := hCtx.trans hNat
  dsimp only [deltaCollapseS3SourceRightCompare]
  simp only [_root_.id, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂Iso_inv,
    Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.twoFactorComparisonIso,
    Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  change
    cU.inv ≫ mU.map₂ eR.inv ≫
        mU.map₂ pComp.hom ≫ cP.hom =
      (mU.map₂ zX ▷ mU.map gU) ≫
        (mU.map fP ◁ mU.map₂ zY)
  exact hAll

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCollapseS3_qL_source_split
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let x : (f₀, e₀) ⟶ (f₀, e₁) := (𝟙 f₀, ι)
    let y : (f₀, e₁) ⟶ (f₁, e₁) := (v, 𝟙 e₁)
    let Hf := G.homPf (F.obj a) (F.obj b)
    let Hi := G.homPf (F.obj b) (F.obj b)
    let mU := TricategoryStruct.comp'
      (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
      (c := G.obj (F.obj b))
    let kX : mU.map (𝟙 (Hf.obj f₀), Hi.map ι) ≅
        mU.map (Hf.map (𝟙 f₀), Hi.map ι) :=
      mU.map₂Iso
        (a := (Hf.obj f₀, Hi.obj e₀))
        (b := (Hf.obj f₀, Hi.obj e₁))
        ((Hf.mapId f₀).symm.prod (Iso.refl (Hi.map ι)))
    let kY : mU.map (Hf.map v, 𝟙 (Hi.obj e₁)) ≅
        mU.map (Hf.map v, Hi.map (𝟙 e₁)) :=
      mU.map₂Iso
        (a := (Hf.obj f₀, Hi.obj e₁))
        (b := (Hf.obj f₁, Hi.obj e₁))
        ((Iso.refl (Hf.map v)).prod (Hi.mapId e₁).symm)
    (deltaCollapseS3SourceLeftCompare F G u).hom ≫
        ((chiSrc G.obj G.homPf
          (F.obj a) (F.obj b) (F.obj b)).mapComp x y).hom =
      (Bicategory.twoFactorComparisonIso kX kY).hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let Hf := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let P := Pseudofunctor.prodMap Hf Hi
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let x : (f₀, e₀) ⟶ (f₀, e₁) := (𝟙 f₀, ι)
  let y : (f₀, e₁) ⟶ (f₁, e₁) := (v, 𝟙 e₁)
  let fU : (Hf.obj f₀, Hi.obj e₀) ⟶
      (Hf.obj f₀, Hi.obj e₁) := (𝟙 (Hf.obj f₀), Hi.map ι)
  let gU : (Hf.obj f₀, Hi.obj e₁) ⟶
      (Hf.obj f₁, Hi.obj e₁) := (Hf.map v, 𝟙 (Hi.obj e₁))
  let fP : (Hf.obj f₀, Hi.obj e₀) ⟶
      (Hf.obj f₀, Hi.obj e₁) := (Hf.map (𝟙 f₀), Hi.map ι)
  let gP : (Hf.obj f₀, Hi.obj e₁) ⟶
      (Hf.obj f₁, Hi.obj e₁) := (Hf.map v, Hi.map (𝟙 e₁))
  let zX : fU ⟶ fP := ((Hf.mapId f₀).inv, 𝟙 (Hi.map ι))
  let zY : gU ⟶ gP := (𝟙 (Hf.map v), (Hi.mapId e₁).inv)
  let kX : mU.map fU ≅ mU.map fP :=
    mU.map₂Iso
      (a := (Hf.obj f₀, Hi.obj e₀))
      (b := (Hf.obj f₀, Hi.obj e₁))
      ((Hf.mapId f₀).symm.prod (Iso.refl (Hi.map ι)))
  let kY : mU.map gU ≅ mU.map gP :=
    mU.map₂Iso
      (a := (Hf.obj f₀, Hi.obj e₁))
      (b := (Hf.obj f₁, Hi.obj e₁))
      ((Iso.refl (Hf.map v)).prod (Hi.mapId e₁).symm)
  let eLf := Hf.mapComp (𝟙 f₀) v ≪≫
    whiskerRightIso (Hf.mapId f₀) (Hf.map v)
  let eLi := Hi.mapComp ι (𝟙 e₁) ≪≫
    whiskerLeftIso (Hi.map ι) (Hi.mapId e₁)
  let eL := eLf.prod eLi
  let cU := mU.mapComp fU gU
  let cM := mU.mapComp fP gU
  let cP := mU.mapComp fP gP
  let pComp := P.mapComp x y
  have hRhsFst :
      ((zX ▷ gU) ≫ (fP ◁ zY)).1 =
        (Hf.mapId f₀).inv ▷ Hf.map v := by
    dsimp [zX, zY, fU, gU, fP]
    simp
  have hRhsSnd :
      ((zX ▷ gU) ≫ (fP ◁ zY)).2 =
        Hi.map ι ◁ (Hi.mapId e₁).inv := by
    dsimp [zX, zY, fU, gU, fP]
    simp
  have hProd :
      eL.inv ≫ pComp.hom =
        (zX ▷ gU) ≫ (fP ◁ zY) := by
    apply Prod.ext
    · dsimp only [eL, eLf, eLi, pComp, P, zX, zY,
        fU, gU, fP, gP, x, y]
      simp only [Pseudofunctor.prodMap_mapComp_hom,
        Iso.prod_inv, Iso.trans_inv, prod_comp,
        Bicategory.whiskerRightIso_inv]
      rw [hRhsFst]
      change
        (((Hf.mapId f₀).inv ▷ Hf.map v) ≫
            (Hf.mapComp (𝟙 f₀) v).inv) ≫
            (Hf.mapComp (𝟙 f₀) v).hom =
          (Hf.mapId f₀).inv ▷ Hf.map v
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · dsimp only [eL, eLf, eLi, pComp, P, zX, zY,
        fU, gU, fP, gP, x, y]
      simp only [Pseudofunctor.prodMap_mapComp_hom,
        Iso.prod_inv, Iso.trans_inv, prod_comp,
        Bicategory.whiskerLeftIso_inv]
      rw [hRhsSnd]
      change
        ((Hi.map ι ◁ (Hi.mapId e₁).inv) ≫
            (Hi.mapComp ι (𝟙 e₁)).inv) ≫
            (Hi.mapComp ι (𝟙 e₁)).hom =
          Hi.map ι ◁ (Hi.mapId e₁).inv
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let A := fU ≫ gU
  let B := fP ≫ gP
  have hMapped := congrArg (fun t : A ⟶ B => mU.map₂ t) hProd
  rw [mU.map₂_comp, mU.map₂_comp] at hMapped
  have hNX := mU.toOplax.mapComp_naturality_left zX gU
  have hNY := mU.toOplax.mapComp_naturality_right fP zY
  change mU.map₂ (zX ▷ gU) ≫ cM.hom =
    cU.hom ≫ (mU.map₂ zX ▷ mU.map gU) at hNX
  change mU.map₂ (fP ◁ zY) ≫ cP.hom =
    cM.hom ≫ (mU.map fP ◁ mU.map₂ zY) at hNY
  have hNX' :
      cU.inv ≫ mU.map₂ (zX ▷ gU) ≫ cM.hom =
        mU.map₂ zX ▷ mU.map gU := by
    calc
      _ = cU.inv ≫ (mU.map₂ (zX ▷ gU) ≫ cM.hom) := rfl
      _ = cU.inv ≫
          (cU.hom ≫ (mU.map₂ zX ▷ mU.map gU)) := by rw [hNX]
      _ = _ := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hNY' :
      cM.inv ≫ mU.map₂ (fP ◁ zY) ≫ cP.hom =
        mU.map fP ◁ mU.map₂ zY := by
    calc
      _ = cM.inv ≫ (mU.map₂ (fP ◁ zY) ≫ cP.hom) := rfl
      _ = cM.inv ≫
          (cM.hom ≫ (mU.map fP ◁ mU.map₂ zY)) := by rw [hNY]
      _ = _ := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hNat :
      cU.inv ≫ mU.map₂ (zX ▷ gU) ≫
          mU.map₂ (fP ◁ zY) ≫ cP.hom =
        (mU.map₂ zX ▷ mU.map gU) ≫
          (mU.map fP ◁ mU.map₂ zY) := by
    calc
      _ = (cU.inv ≫ mU.map₂ (zX ▷ gU) ≫ cM.hom) ≫
          (cM.inv ≫ mU.map₂ (fP ◁ zY) ≫ cP.hom) := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [hNX', hNY']
  have hCtx := congrArg (fun t => cU.inv ≫ t ≫ cP.hom) hMapped
  simp only [Category.assoc] at hCtx
  have hAll := hCtx.trans hNat
  dsimp only [deltaCollapseS3SourceLeftCompare]
  simp only [_root_.id, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', PrelaxFunctor.map₂Iso_inv,
    Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.twoFactorComparisonIso,
    Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  change
    cU.inv ≫ mU.map₂ eL.inv ≫
        mU.map₂ pComp.hom ≫ cP.hom =
      (mU.map₂ zX ▷ mU.map gU) ≫
        (mU.map fP ◁ mU.map₂ zY)
  exact hAll

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCollapseS3_qR_comp
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
      (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
    let X := G.map₂ v ▷ₜ G.map₁ e₀
    let C₁ := G.map₁ f₁ ◁ₜ G.map₂ ι
    let D₁ := G.chiApp f₁ e₁
    let A₀ := G.chiApp f₀ e₀
    let B₀ := G.map₂ (f₀ ◁ₜ ι)
    let Z := G.map₂ (v ▷ₜ e₁)
    let j₁ := G.chiNatWhiskerLeft f₁ ι
    let c := G.chiNatWhiskerRight v e₀
    let d := G.mapSquare (F.iotaInterchange v)
    let nSrc := Bicategory.twoFactorNaturalityIso c d
    ((deltaCollapseS3SourceRightCompare F G u).hom ▷ D₁) ≫
        (G.chiNat qR.1 qR.2).hom ≫
        (A₀ ◁ ((deltaCollapseS3TargetRightCompare F G u).hom ≫ d.hom)) =
      (α_ X C₁ D₁).hom ≫
        ((X ◁ j₁.hom) ≫ nSrc.hom) ≫
        (α_ A₀ B₀ Z).hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let X := G.map₂ v ▷ₜ G.map₁ e₀
  let X₁ := G.map₂ v ▷ₜ G.map₁ e₁
  let C₁ := G.map₁ f₁ ◁ₜ G.map₂ ι
  let D₁ := G.chiApp f₁ e₁
  let A₁ := G.chiApp f₁ e₀
  let B₁ := G.map₂ (f₁ ◁ₜ ι)
  let A₀ := G.chiApp f₀ e₀
  let Y := G.map₂ (v ▷ₜ e₀)
  let B₀ := G.map₂ (f₀ ◁ₜ ι)
  let Z := G.map₂ (v ▷ₜ e₁)
  let j₁ := G.chiNatWhiskerLeft f₁ ι
  let c := G.chiNatWhiskerRight v e₀
  let x : (f₀, e₀) ⟶ (f₁, e₀) := (v, 𝟙 e₀)
  let y : (f₁, e₀) ⟶ (f₁, e₁) := (𝟙 f₁, ι)
  have hComp :=
    (G.chi (F.obj a) (F.obj b) (F.obj b)).hom.naturality_comp x y
  dsimp only [x, y] at hComp
  have hSource := deltaCollapseS3_qR_source_split F G u
  dsimp only at hSource
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.whiskerLeft_comp] at hComp
  let cR := (TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj b)).mapComp
      (a := (f₀, e₀)) (b := (f₁, e₀)) (c := (f₁, e₁))
      (v, 𝟙 e₀) (𝟙 f₁, ι)
  let H := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let kX : X ≅ mU.map (H.map v, Hi.map (𝟙 e₀)) :=
    mU.map₂Iso
      (a := (H.obj f₀, Hi.obj e₀)) (b := (H.obj f₁, Hi.obj e₀))
      ((Iso.refl (H.map v)).prod (Hi.mapId e₀).symm)
  let kY : C₁ ≅ mU.map (H.map (𝟙 f₁), Hi.map ι) :=
    mU.map₂Iso
      (a := (H.obj f₁, Hi.obj e₀)) (b := (H.obj f₁, Hi.obj e₁))
      ((H.mapId f₁).symm.prod (Iso.refl (Hi.map ι)))
  let nX := G.chiNat v (𝟙 e₀)
  let nY := G.chiNat (𝟙 f₁) ι
  have hC : c.hom = (kX.hom ▷ A₁) ≫ nX.hom := by
    change c.hom = c.hom
    rfl
  have hJ : j₁.hom = (kY.hom ▷ D₁) ≫ nY.hom := by
    change j₁.hom = j₁.hom
    rfl
  change
    (G.chiNat (v ≫ 𝟙 f₁) (𝟙 e₀ ≫ ι)).hom ≫
        (G.chiApp f₀ e₀ ◁ H.map₂ cR.hom) ≫
        (G.chiApp f₀ e₀ ◁
          (H.mapComp (v ▷ₜ e₀) (f₁ ◁ₜ ι)).hom) = _ at hComp
  let d := G.mapSquare (F.iotaInterchange v)
  let appA := G.chiApp f₀ e₀
  let tail := appA ◁ d.hom
  have hCompTail := congrArg (fun z => z ≫ tail) hComp
  simp only [Category.assoc] at hCompTail
  simp only [Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.prodMap_map] at hCompTail
  dsimp only [deltaCollapseS3SourceRightCompare,
    deltaCollapseS3TargetRightCompare,
    TrihomData.chiNatWhiskerLeft] at hCompTail ⊢
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Pseudofunctor.map₂Iso_hom',
    Category.assoc, _root_.id] at hCompTail ⊢
  rw [hCompTail]
  let appC := G.chiApp f₁ e₁
  have hSourceApp := congrArg (fun z => z ▷ appC) hSource
  simp only [Bicategory.comp_whiskerRight] at hSourceApp
  dsimp only [deltaCollapseS3SourceRightCompare] at hSourceApp
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
    Bicategory.twoFactorComparisonIso,
    Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.map₂Iso_hom', _root_.id] at hSourceApp
  rw [← Category.assoc, hSourceApp]
  bicategory
  simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory
  have hCB := congrArg (fun z => z ▷ B₁) hC
  simp only [Bicategory.comp_whiskerRight] at hCB
  let fP : (H.obj f₀, Hi.obj e₀) ⟶ (H.obj f₁, Hi.obj e₀) :=
    (H.map v, Hi.map (𝟙 e₀))
  let gP : (H.obj f₁, Hi.obj e₀) ⟶ (H.obj f₁, Hi.obj e₁) :=
    (H.map (𝟙 f₁), Hi.map ι)
  let Xr := mU.map fP
  let Cr := mU.map gP
  let post := (α_ A₀ Y B₁).hom ≫ (A₀ ◁ d.hom)
  have hExchangeCore := reassocWhiskerExchange kX.hom j₁.hom
  have hExchangePacket :
      (α_ X C₁ D₁).hom ≫
          (X ◁ j₁.hom) ≫
          (α_ X A₁ B₁).inv ≫
          (c.hom ▷ B₁) ≫ post =
        ((kX.hom ▷ C₁) ▷ D₁) ≫
          (α_ Xr C₁ D₁).hom ≫
          (Xr ◁ j₁.hom) ≫
          (α_ Xr A₁ B₁).inv ≫
          (nX.hom ▷ B₁) ≫ post := by
    calc
      _ = (α_ X C₁ D₁).hom ≫
            (X ◁ j₁.hom) ≫
            (α_ X A₁ B₁).inv ≫
            ((kX.hom ▷ A₁) ▷ B₁) ≫
            (nX.hom ▷ B₁) ≫ post := by
          rw [hCB]
          simp only [Category.assoc]
      _ = _ := by
          have hCtx := congrArg
            (fun z => z ≫ (nX.hom ▷ B₁) ≫ post) hExchangeCore
          simpa only [Category.assoc] using hCtx
  have hExchangeExpanded := hExchangePacket
  simp only [hJ, Bicategory.whiskerLeft_comp,
    Category.assoc] at hExchangeExpanded
  bicat_normalize using hExchangeExpanded

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCollapseS3_qL_raw_comp
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
      (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
    let D₁ := G.chiApp f₁ e₁
    let C₀ := G.map₁ f₀ ◁ₜ G.map₂ ι
    let X₁ := G.map₂ v ▷ₜ G.map₁ e₁
    let A₁ := G.chiApp f₀ e₁
    let A₀ := G.chiApp f₀ e₀
    let B₀ := G.map₂ (f₀ ◁ₜ ι)
    let Z := G.map₂ (v ▷ₜ e₁)
    let H := G.homPf (F.obj a) (F.obj b)
    let Hi := G.homPf (F.obj b) (F.obj b)
    let mU := TricategoryStruct.comp'
      (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
      (c := G.obj (F.obj b))
    let kX : C₀ ≅ mU.map (H.map (𝟙 f₀), Hi.map ι) :=
      mU.map₂Iso ((H.mapId f₀).symm.prod (Iso.refl (Hi.map ι)))
    let kY : X₁ ≅ mU.map (H.map v, Hi.map (𝟙 e₁)) :=
      mU.map₂Iso ((Iso.refl (H.map v)).prod (Hi.mapId e₁).symm)
    let nX := G.chiNat (𝟙 f₀) ι
    let nY := G.chiNat v (𝟙 e₁)
    let Xr := mU.map (H.map (𝟙 f₀), Hi.map ι)
    let bx := deltaCollapse_s3_bx F G u
    (((bx.hom ≫ (deltaCollapseS3SourceLeftCompare F G u).hom) ▷ D₁) ≫
        (G.chiNat qL.1 qL.2).hom ≫
        (A₀ ◁ (deltaCollapseS3TargetLeftCompare F G u).hom)) =
      (bx.hom ▷ D₁) ≫
        ((kX.hom ▷ X₁) ▷ D₁) ≫
        (α_ Xr X₁ D₁).hom ≫
        (Xr ◁ (kY.hom ▷ D₁)) ≫
        (Xr ◁ nY.hom) ≫
        (α_ Xr A₁ Z).inv ≫
        (nX.hom ▷ Z) ≫
        (α_ A₀ B₀ Z).hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let D₁ := (G.chi (F.obj a) (F.obj b) (F.obj b)).hom.app (f₁, e₁)
  let C₀ := G.map₁ f₀ ◁ₜ G.map₂ ι
  let X₁ := G.map₂ v ▷ₜ G.map₁ e₁
  let A₁ := G.chiApp f₀ e₁
  let Z := G.map₂ (v ▷ₜ e₁)
  let A₀ := G.chiApp f₀ e₀
  let B₀ := G.map₂ (f₀ ◁ₜ ι)
  let bx := deltaCollapse_s3_bx F G u
  let x : (f₀, e₀) ⟶ (f₀, e₁) := (𝟙 f₀, ι)
  let y : (f₀, e₁) ⟶ (f₁, e₁) := (v, 𝟙 e₁)
  have hComp :=
    (G.chi (F.obj a) (F.obj b) (F.obj b)).hom.naturality_comp x y
  dsimp only [x, y] at hComp
  have hSource := deltaCollapseS3_qL_source_split F G u
  dsimp only at hSource
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Bicategory.whiskerLeft_comp] at hComp
  let mT := TricategoryStruct.comp'
    (a := F.obj a) (b := F.obj b) (c := F.obj b)
  let H := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let cL := mT.mapComp
    (a := (f₀, e₀)) (b := (f₀, e₁)) (c := (f₁, e₁))
    (𝟙 f₀, ι) (v, 𝟙 e₁)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let kX : C₀ ≅ mU.map (H.map (𝟙 f₀), Hi.map ι) :=
    mU.map₂Iso
      (a := (H.obj f₀, Hi.obj e₀)) (b := (H.obj f₀, Hi.obj e₁))
      ((H.mapId f₀).symm.prod (Iso.refl (Hi.map ι)))
  let kY : X₁ ≅ mU.map (H.map v, Hi.map (𝟙 e₁)) :=
    mU.map₂Iso
      (a := (H.obj f₀, Hi.obj e₁)) (b := (H.obj f₁, Hi.obj e₁))
      ((Iso.refl (H.map v)).prod (Hi.mapId e₁).symm)
  let nX := G.chiNat (𝟙 f₀) ι
  let nY := G.chiNat v (𝟙 e₁)
  change
    (G.chiNat (𝟙 f₀ ≫ v) (ι ≫ 𝟙 e₁)).hom ≫
        (A₀ ◁ H.map₂ cL.hom) ≫
        (A₀ ◁ (H.mapComp (f₀ ◁ₜ ι) (v ▷ₜ e₁)).hom) = _ at hComp
  let appC := D₁
  let head := ((bx.hom ≫
    (deltaCollapseS3SourceLeftCompare F G u).hom) ▷ appC)
  have hCompHead := congrArg (fun z => head ≫ z) hComp
  simp only [Pseudofunctor.prodMap_mapComp_hom,
    Pseudofunctor.prodMap_map] at hCompHead
  dsimp only [head, bx, appC, H, cL, mT, v, ι, f₀, f₁, e₀, e₁] at hCompHead
  dsimp only [deltaCollapse_s3_bx,
    deltaCollapseS3SourceLeftCompare,
    deltaCollapseS3TargetLeftCompare,
    TrihomData.chiNatWhiskerLeft] at hCompHead ⊢
  simp only [squareTensorLeft, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeft_comp,
    Pseudofunctor.map₂Iso_hom', Category.assoc, _root_.id] at hCompHead ⊢
  rw [hCompHead]
  have hSourceApp := congrArg (fun z => z ▷ appC) hSource
  simp only [Bicategory.comp_whiskerRight] at hSourceApp
  dsimp only [deltaCollapseS3SourceLeftCompare] at hSourceApp
  simp only [Pseudofunctor.comp_mapComp_hom_component,
    Pseudofunctor.prodMap_mapComp_hom, Pseudofunctor.prodMap_map,
    Bicategory.twoFactorComparisonIso,
    Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.map₂Iso_hom', _root_.id] at hSourceApp
  have hSourceCtx := congrArg
    (fun z => (bx.hom ▷ appC) ≫ z) hSourceApp
  dsimp only [bx, deltaCollapse_s3_bx] at hSourceCtx
  simp only [squareTensorLeft, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom', Bicategory.comp_whiskerRight,
    Category.assoc] at hSourceCtx
  dsimp only [appC] at hSourceCtx
  simp only [Bicategory.comp_whiskerRight, Category.assoc]
  bicat_rewrite using hSourceCtx
  bicategory

set_option backward.isDefEq.respectTransparency false in
private lemma deltaCollapseS3_qL_comp
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
      (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
    let X := G.map₂ v ▷ₜ G.map₁ e₀
    let C₁ := G.map₁ f₁ ◁ₜ G.map₂ ι
    let D₁ := G.chiApp f₁ e₁
    let A₀ := G.chiApp f₀ e₀
    let B₀ := G.map₂ (f₀ ◁ₜ ι)
    let Z := G.map₂ (v ▷ₜ e₁)
    let bx := deltaCollapse_s3_bx F G u
    let cx := G.chiNatWhiskerRight v e₁
    let nTgt := Bicategory.twoFactorNaturalityIso bx cx
    let j₀ := G.chiNatWhiskerLeft f₀ ι
    (((bx.hom ≫ (deltaCollapseS3SourceLeftCompare F G u).hom) ▷ D₁) ≫
        (G.chiNat qL.1 qL.2).hom ≫
        (A₀ ◁ (deltaCollapseS3TargetLeftCompare F G u).hom)) =
      (α_ X C₁ D₁).hom ≫
        (nTgt.hom ≫ (j₀.hom ▷ Z)) ≫
        (α_ A₀ B₀ Z).hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let X := G.map₂ v ▷ₜ G.map₁ e₀
  let C₁ := G.map₁ f₁ ◁ₜ G.map₂ ι
  let D₁ := G.chiApp f₁ e₁
  let C₀ := G.map₁ f₀ ◁ₜ G.map₂ ι
  let X₁ := G.map₂ v ▷ₜ G.map₁ e₁
  let A₁ := G.chiApp f₀ e₁
  let Z := G.map₂ (v ▷ₜ e₁)
  let A₀ := G.chiApp f₀ e₀
  let B₀ := G.map₂ (f₀ ◁ₜ ι)
  let bx := deltaCollapse_s3_bx F G u
  let cx := G.chiNatWhiskerRight v e₁
  let j₀ := G.chiNatWhiskerLeft f₀ ι
  let H := G.homPf (F.obj a) (F.obj b)
  let Hi := G.homPf (F.obj b) (F.obj b)
  let mU := TricategoryStruct.comp'
    (a := G.obj (F.obj a)) (b := G.obj (F.obj b))
    (c := G.obj (F.obj b))
  let kX : C₀ ≅ mU.map (H.map (𝟙 f₀), Hi.map ι) :=
    mU.map₂Iso ((H.mapId f₀).symm.prod (Iso.refl (Hi.map ι)))
  let kY : X₁ ≅ mU.map (H.map v, Hi.map (𝟙 e₁)) :=
    mU.map₂Iso ((Iso.refl (H.map v)).prod (Hi.mapId e₁).symm)
  let nX := G.chiNat (𝟙 f₀) ι
  let nY := G.chiNat v (𝟙 e₁)
  let fP : (H.obj f₀, Hi.obj e₀) ⟶ (H.obj f₀, Hi.obj e₁) :=
    (H.map (𝟙 f₀), Hi.map ι)
  let Xr := mU.map fP
  have hRaw := deltaCollapseS3_qL_raw_comp F G u
  dsimp only at hRaw
  rw [hRaw]
  have hC : j₀.hom = (kX.hom ▷ A₁) ≫ nX.hom := by
    change j₀.hom = j₀.hom
    rfl
  have hJ : cx.hom = (kY.hom ▷ D₁) ≫ nY.hom := by
    change cx.hom = cx.hom
    rfl
  let post := (α_ A₀ B₀ Z).hom
  have hExchangeCore := reassocWhiskerExchange kX.hom cx.hom
  have hExchangePacket :
      (α_ C₀ X₁ D₁).hom ≫
          (C₀ ◁ cx.hom) ≫
          (α_ C₀ A₁ Z).inv ≫
          (j₀.hom ▷ Z) ≫ post =
        ((kX.hom ▷ X₁) ▷ D₁) ≫
          (α_ Xr X₁ D₁).hom ≫
          (Xr ◁ cx.hom) ≫
          (α_ Xr A₁ Z).inv ≫
          (nX.hom ▷ Z) ≫ post := by
    calc
      _ = (α_ C₀ X₁ D₁).hom ≫
            (C₀ ◁ cx.hom) ≫
            (α_ C₀ A₁ Z).inv ≫
            ((kX.hom ▷ A₁) ▷ Z) ≫
            (nX.hom ▷ Z) ≫ post := by
          rw [hC, Bicategory.comp_whiskerRight]
          simp only [Category.assoc]
      _ = _ := by
          have hCtx := congrArg
            (fun z => z ≫ (nX.hom ▷ Z) ≫ post) hExchangeCore
          simpa only [Category.assoc] using hCtx
  have hExchangeExpanded := hExchangePacket
  simp only [hJ, Bicategory.whiskerLeft_comp,
    Category.assoc] at hExchangeExpanded
  have hExchangeCtx := congrArg
    (fun z => (bx.hom ▷ D₁) ≫ z) hExchangeExpanded
  rw [hExchangeCtx.symm]
  have hJLeft := congrArg (fun z => C₀ ◁ z) hJ
  simp only [Bicategory.whiskerLeft_comp] at hJLeft
  let preJ := (bx.hom ▷ D₁) ≫ (α_ C₀ X₁ D₁).hom
  let postJ := (α_ C₀ A₁ Z).inv ≫ (j₀.hom ▷ Z) ≫ post
  have hJCtx := congrArg (fun z => preJ ≫ z ≫ postJ) hJLeft.symm
  simp only [Category.assoc] at hJCtx
  dsimp only [preJ, postJ] at hJCtx
  simp only [Category.assoc] at hJCtx
  rw [hJCtx]
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Category.assoc]
  dsimp only [post]
  simp only [Iso.symm_hom, Iso.hom_inv_id_assoc]
  dsimp only [bx, cx, j₀, D₁, C₀, X₁, A₁, Z, A₀, B₀]

private lemma deltaCollapseS3_naturality_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
      (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
    let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
      (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
    let βRL : qR ⟶ qL :=
      ((slideIota v).symm.hom, (slideIota ι).hom)
    ((chiSrc G.obj G.homPf
        (F.obj a) (F.obj b) (F.obj b)).map₂ βRL ▷
          G.chiApp f₁ e₁) ≫
        (G.chiNat qL.1 qL.2).hom =
      (G.chiNat qR.1 qR.2).hom ≫
        (G.chiApp f₀ e₀ ◁
          (chiTgt G.obj G.homPf
            (F.obj a) (F.obj b) (F.obj b)).map₂ βRL) := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
    (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
  let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
    (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
  let βRL : qR ⟶ qL :=
    ((show (v ≫ 𝟙 f₁) ⟶ (𝟙 f₀ ≫ v) from
      (slideIota v).symm.hom), (slideIota ι).hom)
  exact (G.chi (F.obj a) (F.obj b) (F.obj b)).hom.naturality_naturality
    (a := (f₀, e₀)) (b := (f₁, e₁))
    (f := qR) (g := qL) βRL

private lemma deltaCollapseS3_middle
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let X := G.map₂ v ▷ₜ G.map₁ e₀
    let C₁ := G.map₁ f₁ ◁ₜ G.map₂ ι
    let D₁ := G.chiApp f₁ e₁
    let A₀ := G.chiApp f₀ e₀
    let B₀ := G.map₂ (f₀ ◁ₜ ι)
    let Z := G.map₂ (v ▷ₜ e₁)
    let bx := deltaCollapse_s3_bx F G u
    let cx := G.chiNatWhiskerRight v e₁
    let nTgt := Bicategory.twoFactorNaturalityIso bx cx
    let j₀ := G.chiNatWhiskerLeft f₀ ι
    let j₁ := G.chiNatWhiskerLeft f₁ ι
    let c := G.chiNatWhiskerRight v e₀
    let d := G.mapSquare (F.iotaInterchange v)
    let nSrc := Bicategory.twoFactorNaturalityIso c d
    (α_ X C₁ D₁).hom ≫
        (nTgt.hom ≫ (j₀.hom ▷ Z)) ≫
        (α_ A₀ B₀ Z).hom =
      (α_ X C₁ D₁).hom ≫
        ((X ◁ j₁.hom) ≫ nSrc.hom) ≫
        (α_ A₀ B₀ Z).hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let qR : (f₀, e₀) ⟶ (f₁, e₁) :=
    (v ≫ 𝟙 f₁, 𝟙 e₀ ≫ ι)
  let qL : (f₀, e₀) ⟶ (f₁, e₁) :=
    (𝟙 f₀ ≫ v, ι ≫ 𝟙 e₁)
  let βRL : qR ⟶ qL :=
    ((slideIota v).symm.hom, (slideIota ι).hom)
  let χS := chiSrc G.obj G.homPf
    (F.obj a) (F.obj b) (F.obj b)
  let χT := chiTgt G.obj G.homPf
    (F.obj a) (F.obj b) (F.obj b)
  let SL := deltaCollapseS3SourceLeftCompare F G u
  let SR := deltaCollapseS3SourceRightCompare F G u
  let TL := deltaCollapseS3TargetLeftCompare F G u
  let TR := deltaCollapseS3TargetRightCompare F G u
  let bx := deltaCollapse_s3_bx F G u
  let d := G.mapSquare (F.iotaInterchange v)
  let appA := G.chiApp f₀ e₀
  let appC := G.chiApp f₁ e₁
  let nL := G.chiNat qL.1 qL.2
  let nR := G.chiNat qR.1 qR.2
  have hSrc : bx.hom ≫ SL.hom = SR.hom ≫ χS.map₂ βRL := by
    simpa only [v, ι, f₀, f₁, e₀, e₁, qR, qL, βRL,
      χS, SL, SR, bx] using deltaCollapseS3_source_face F G u
  have hNat :
      (χS.map₂ βRL ▷ appC) ≫ nL.hom =
        nR.hom ≫ (appA ◁ χT.map₂ βRL) := by
    simpa only [v, ι, f₀, f₁, e₀, e₁, qR, qL, βRL,
      χS, χT, appA, appC, nL, nR] using
      deltaCollapseS3_naturality_naturality F G u
  have hTgt : TR.hom ≫ d.hom = χT.map₂ βRL ≫ TL.hom := by
    simpa only [v, ι, f₀, f₁, e₀, e₁, qR, qL, βRL,
      χT, TL, TR, d] using deltaCollapseS3_target_face F G u
  have hSrcCtx := congrArg
    (fun z => (z ▷ appC) ≫ nL.hom ≫ (appA ◁ TL.hom)) hSrc
  have hNatCtx := congrArg
    (fun z => (SR.hom ▷ appC) ≫ z ≫ (appA ◁ TL.hom)) hNat
  have hTgtCtx := congrArg
    (fun z => (SR.hom ▷ appC) ≫ nR.hom ≫ (appA ◁ z)) hTgt.symm
  have hCore :
      (((bx.hom ≫ SL.hom) ▷ appC) ≫ nL.hom ≫
          (appA ◁ TL.hom)) =
        (SR.hom ▷ appC) ≫ nR.hom ≫
          (appA ◁ (TR.hom ≫ d.hom)) := by
    calc
      _ = ((SR.hom ≫ χS.map₂ βRL) ▷ appC) ≫ nL.hom ≫
          (appA ◁ TL.hom) := by exact hSrcCtx
      _ = (SR.hom ▷ appC) ≫
          ((χS.map₂ βRL ▷ appC) ≫ nL.hom) ≫
          (appA ◁ TL.hom) := by bicategory
      _ = (SR.hom ▷ appC) ≫
          (nR.hom ≫ (appA ◁ χT.map₂ βRL)) ≫
          (appA ◁ TL.hom) := by exact hNatCtx
      _ = (SR.hom ▷ appC) ≫ nR.hom ≫
          (appA ◁ (χT.map₂ βRL ≫ TL.hom)) := by bicategory
      _ = _ := by exact hTgtCtx
  have hQL := deltaCollapseS3_qL_comp F G u
  have hQR := deltaCollapseS3_qR_comp F G u
  dsimp only at hQL hQR
  exact hQL.symm.trans (hCore.trans hQR)

private lemma deltaCollapseS3_forward
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let ι := F.iotaApp b
    let f₀ := F.map₁ f
    let f₁ := F.map₁ f'
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let X := G.map₂ v ▷ₜ G.map₁ e₀
    let Z := G.map₂ (v ▷ₜ e₁)
    let bx := deltaCollapse_s3_bx F G u
    let cx := G.chiNatWhiskerRight v e₁
    let nTgt := Bicategory.twoFactorNaturalityIso bx cx
    let j₀ := G.chiNatWhiskerLeft f₀ ι
    let j₁ := G.chiNatWhiskerLeft f₁ ι
    let c := G.chiNatWhiskerRight v e₀
    let d := G.mapSquare (F.iotaInterchange v)
    let nSrc := Bicategory.twoFactorNaturalityIso c d
    nTgt.hom ≫ (j₀.hom ▷ Z) =
      (X ◁ j₁.hom) ≫ nSrc.hom := by
  have hMiddle := deltaCollapseS3_middle F G u
  dsimp only at hMiddle ⊢
  bicat_normalize using hMiddle

private lemma deltaCollapse_s3_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let v := F.map₂ u
    let e₀ := 𝟙 (F.obj b)
    let e₁ := F.map₁ (𝟙 b)
    let X := G.map₂ v ▷ₜ G.map₁ e₀
    let Z := G.map₂ (v ▷ₜ e₁)
    let bx := deltaCollapse_s3_bx F G u
    let cx := G.chiNatWhiskerRight v e₁
    let nTgt := Bicategory.twoFactorNaturalityIso bx cx
    let c := G.chiNatWhiskerRight v e₀
    let d := G.mapSquare (F.iotaInterchange v)
    let nSrc := Bicategory.twoFactorNaturalityIso c d
    nSrc.hom ≫ ((deltaCollapse_s3_inner F G f).hom ▷ Z) =
      (X ◁ (deltaCollapse_s3_inner F G f').hom) ≫ nTgt.hom := by
  dsimp only
  let v := F.map₂ u
  let ι := F.iotaApp b
  let f₀ := F.map₁ f
  let f₁ := F.map₁ f'
  let e₀ := 𝟙 (F.obj b)
  let e₁ := F.map₁ (𝟙 b)
  let X := G.map₂ v ▷ₜ G.map₁ e₀
  let Z := G.map₂ (v ▷ₜ e₁)
  let bx := deltaCollapse_s3_bx F G u
  let cx := G.chiNatWhiskerRight v e₁
  let nTgt := Bicategory.twoFactorNaturalityIso bx cx
  let j₀ := G.chiNatWhiskerLeft f₀ ι
  let j₁ := G.chiNatWhiskerLeft f₁ ι
  let c := G.chiNatWhiskerRight v e₀
  let d := G.mapSquare (F.iotaInterchange v)
  let nSrc := Bicategory.twoFactorNaturalityIso c d
  have hForward :
      nTgt.hom ≫ (j₀.hom ▷ Z) =
        (X ◁ j₁.hom) ≫ nSrc.hom := by
    simpa only [v, ι, f₀, f₁, e₀, e₁, X, Z,
      bx, cx, nTgt, j₀, j₁, c, d, nSrc] using
      deltaCollapseS3_forward F G u
  have hInv := Bicategory.isoNaturalityInv
    nTgt.hom nSrc.hom j₀ j₁ hForward
  simpa only [deltaCollapse_s3_inner, Iso.symm_hom] using hInv

private def deltaCollapseP1 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :=
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
  let C := G.chiApp x (𝟙 (F.obj b))
  let D := G.map₂ (x ◁ₜ F.iotaApp b)
  let E := G.map₂ (F.chiApp f (𝟙 b))
  A ≫ (B ≫ (C ≫ (D ≫ E)))

private def deltaCollapseP2 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :=
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
  let C := G.chiApp x (𝟙 (F.obj b))
  let D := G.map₂ (x ◁ₜ F.iotaApp b)
  let E := G.map₂ (F.chiApp f (𝟙 b))
  A ≫ (B ≫ ((C ≫ D) ≫ E))

private def deltaCollapseP3 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :=
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
  let Bx := G.map₁ x ◁ₜ G.map₂ (F.iotaApp b)
  let Cx := G.chiApp x (F.map₁ (𝟙 b))
  let E := G.map₂ (F.chiApp f (𝟙 b))
  A ≫ (B ≫ ((Bx ≫ Cx) ≫ E))

private def deltaCollapseP4 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :=
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
  let Bx := G.map₁ x ◁ₜ G.map₂ (F.iotaApp b)
  let Cx := G.chiApp x (F.map₁ (𝟙 b))
  let E := G.map₂ (F.chiApp f (𝟙 b))
  A ≫ (B ≫ (Bx ≫ (Cx ≫ E)))

private def deltaCollapseP5 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :=
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
  let Bx := G.map₁ x ◁ₜ G.map₂ (F.iotaApp b)
  let Cx := G.chiApp x (F.map₁ (𝟙 b))
  let E := G.map₂ (F.chiApp f (𝟙 b))
  A ≫ ((B ≫ Bx) ≫ (Cx ≫ E))

private def deltaCollapseP6 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :=
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let BK := G.map₁ x ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  let Cx := G.chiApp x (F.map₁ (𝟙 b))
  let E := G.map₂ (F.chiApp f (𝟙 b))
  A ≫ (BK ≫ (Cx ≫ E))

private def deltaCollapseStage1 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    G.deltaTgt (F.map₁ f) ≫ deltaTail F G f ≅ deltaCollapseP1 F G f := by
  dsimp only [deltaCollapseP1, deltaTail, TrihomData.deltaTgt]
  exact bicategoricalIso _ _

private def deltaCollapseStage2 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    deltaCollapseP1 F G f ≅ deltaCollapseP2 F G f := by
  dsimp only [deltaCollapseP1, deltaCollapseP2]
  exact whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm)

private def deltaCollapseStage3 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    deltaCollapseP2 F G f ≅ deltaCollapseP3 F G f := by
  dsimp only [deltaCollapseP2, deltaCollapseP3]
  exact whiskerLeftIso _
    (whiskerLeftIso _
      (whiskerRightIso
        (G.chiNatWhiskerLeft (F.map₁ f) (F.iotaApp b)).symm _))

private def deltaCollapseStage4 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    deltaCollapseP3 F G f ≅ deltaCollapseP4 F G f := by
  dsimp only [deltaCollapseP3, deltaCollapseP4]
  exact whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _))

private def deltaCollapseStage5 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    deltaCollapseP4 F G f ≅ deltaCollapseP5 F G f := by
  dsimp only [deltaCollapseP4, deltaCollapseP5]
  exact whiskerLeftIso _ (α_ _ _ _).symm

private def deltaCollapseStage6 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    deltaCollapseP5 F G f ≅ deltaCollapseP6 F G f := by
  dsimp only [deltaCollapseP5, deltaCollapseP6]
  exact whiskerLeftIso _
    (whiskerRightIso
      (whiskerLeftComp (G.map₁ (F.map₁ f))
        (G.iotaApp (F.obj b)) (G.map₂ (F.iotaApp b))).symm _)

private def deltaCollapseStage7 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    deltaCollapseP6 F G f ≅ deltaCompTgtExpanded F G f := by
  dsimp only [deltaCollapseP6, deltaCompTgtExpanded]
  exact bicategoricalIso _ _

private def deltaCollapseN1 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ deltaCollapseP1 F G f' ≅
      deltaCollapseP1 F G f ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  let aN := rUnitInvNat (G.map₂ (F.map₂ u))
  let bN := G.iotaInterchange (G.map₂ (F.map₂ u))
  let cN := G.chiNatWhiskerRight (F.map₂ u) (𝟙 (F.obj b))
  let dN := G.mapSquare (F.iotaInterchange (F.map₂ u))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  Bicategory.twoFactorNaturalityIso aN
    (Bicategory.twoFactorNaturalityIso bN
      (Bicategory.twoFactorNaturalityIso cN
        (Bicategory.twoFactorNaturalityIso dN eN)))

private def deltaCollapseN2 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ deltaCollapseP2 F G f' ≅
      deltaCollapseP2 F G f ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  let aN := rUnitInvNat (G.map₂ (F.map₂ u))
  let bN := G.iotaInterchange (G.map₂ (F.map₂ u))
  let cN := G.chiNatWhiskerRight (F.map₂ u) (𝟙 (F.obj b))
  let dN := G.mapSquare (F.iotaInterchange (F.map₂ u))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  Bicategory.twoFactorNaturalityIso aN
    (Bicategory.twoFactorNaturalityIso bN
      (Bicategory.twoFactorNaturalityIso
        (Bicategory.twoFactorNaturalityIso cN dN) eN))

private def deltaCollapseN3 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ deltaCollapseP3 F G f' ≅
      deltaCollapseP3 F G f ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  let aN := rUnitInvNat (G.map₂ (F.map₂ u))
  let bN := G.iotaInterchange (G.map₂ (F.map₂ u))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  Bicategory.twoFactorNaturalityIso aN
    (Bicategory.twoFactorNaturalityIso bN
      (Bicategory.twoFactorNaturalityIso
        (deltaCollapse_s3_innerIso F G u) eN))

private def deltaCollapseN4 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ deltaCollapseP4 F G f' ≅
      deltaCollapseP4 F G f ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  let aN := rUnitInvNat (G.map₂ (F.map₂ u))
  let bN := G.iotaInterchange (G.map₂ (F.map₂ u))
  let bxN := deltaCollapse_s3_bx F G u
  let jN := G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  Bicategory.twoFactorNaturalityIso aN
    (Bicategory.twoFactorNaturalityIso bN
      (Bicategory.twoFactorNaturalityIso bxN
        (Bicategory.twoFactorNaturalityIso jN eN)))

private def deltaCollapseN5 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ deltaCollapseP5 F G f' ≅
      deltaCollapseP5 F G f ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  let aN := rUnitInvNat (G.map₂ (F.map₂ u))
  let bN := G.iotaInterchange (G.map₂ (F.map₂ u))
  let bxN := deltaCollapse_s3_bx F G u
  let jN := G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  Bicategory.twoFactorNaturalityIso aN
    (Bicategory.twoFactorNaturalityIso
      (Bicategory.twoFactorNaturalityIso bN bxN)
      (Bicategory.twoFactorNaturalityIso jN eN))

private def deltaCollapseN6 (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    G.map₂ (F.map₂ u) ≫ deltaCollapseP6 F G f' ≅
      deltaCollapseP6 F G f ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)) :=
  let w := G.map₂ (F.map₂ u)
  let aN := rUnitInvNat w
  let iN := (squareTensorRight (slideIota w)
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))).symm
  let jN := G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  Bicategory.twoFactorNaturalityIso aN
    (Bicategory.twoFactorNaturalityIso iN
      (Bicategory.twoFactorNaturalityIso jN eN))

private lemma deltaCollapseStage2_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaCollapseN1 F G u).hom ≫
        ((deltaCollapseStage2 F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseStage2 F G f').hom) ≫
        (deltaCollapseN2 F G u).hom := by
  let w := G.map₂ (F.map₂ u)
  let aN := rUnitInvNat w
  let bN := G.iotaInterchange w
  let cN := G.chiNatWhiskerRight (F.map₂ u) (𝟙 (F.obj b))
  let dN := G.mapSquare (F.iotaInterchange (F.map₂ u))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  let deN := Bicategory.twoFactorNaturalityIso dN eN
  let cdeN := Bicategory.twoFactorNaturalityIso cN deN
  let cdN := Bicategory.twoFactorNaturalityIso cN dN
  let cdeN' := Bicategory.twoFactorNaturalityIso cdN eN
  let x₀ := F.map₁ f
  let x₁ := F.map₁ f'
  let A₀ := rUnit₂Inv (G.map₁ x₀)
  let A₁ := rUnit₂Inv (G.map₁ x₁)
  let B₀ := G.map₁ x₀ ◁ₜ G.iotaApp (F.obj b)
  let B₁ := G.map₁ x₁ ◁ₜ G.iotaApp (F.obj b)
  let C₀ := G.chiApp x₀ (𝟙 (F.obj b))
  let C₁ := G.chiApp x₁ (𝟙 (F.obj b))
  let D₀ := G.map₂ (x₀ ◁ₜ F.iotaApp b)
  let D₁ := G.map₂ (x₁ ◁ₜ F.iotaApp b)
  let E₀ := G.map₂ (F.chiApp f (𝟙 b))
  let E₁ := G.map₂ (F.chiApp f' (𝟙 b))
  let r₀ := (α_ C₀ D₀ E₀).symm
  let r₁ := (α_ C₁ D₁ E₁).symm
  let bStage₀ := Bicategory.twoFactorComparisonIso (Iso.refl B₀) r₀
  let bStage₁ := Bicategory.twoFactorComparisonIso (Iso.refl B₁) r₁
  have hCore := Bicategory.twoFactorNaturalityIso_assoc cN dN eN
  have hB := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl B₀) (Iso.refl B₁) r₀ r₁
    bN bN cdeN cdeN' (by simp) hCore
  have hA := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl A₀) (Iso.refl A₁) bStage₀ bStage₁
    aN aN (Bicategory.twoFactorNaturalityIso bN cdeN)
    (Bicategory.twoFactorNaturalityIso bN cdeN') (by simp) hB
  simpa only [deltaCollapseN1, deltaCollapseN2,
    deltaCollapseStage2, deltaCollapseP1, deltaCollapseP2,
    aN, bN, cN, dN, eN, deN, cdeN, cdN, cdeN',
    x₀, x₁, A₀, A₁, B₀, B₁, C₀, C₁, D₀, D₁, E₀, E₁,
    r₀, r₁, bStage₀, bStage₁,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, _root_.id] using hA

private lemma deltaCollapseStage4_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaCollapseN3 F G u).hom ≫
        ((deltaCollapseStage4 F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseStage4 F G f').hom) ≫
        (deltaCollapseN4 F G u).hom := by
  let w := G.map₂ (F.map₂ u)
  let aN := rUnitInvNat w
  let bN := G.iotaInterchange w
  let bxN := deltaCollapse_s3_bx F G u
  let jN := G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  let bjN := Bicategory.twoFactorNaturalityIso bxN jN
  let beforeN := Bicategory.twoFactorNaturalityIso bjN eN
  let jeN := Bicategory.twoFactorNaturalityIso jN eN
  let afterN := Bicategory.twoFactorNaturalityIso bxN jeN
  let x₀ := F.map₁ f
  let x₁ := F.map₁ f'
  let A₀ := rUnit₂Inv (G.map₁ x₀)
  let A₁ := rUnit₂Inv (G.map₁ x₁)
  let B₀ := G.map₁ x₀ ◁ₜ G.iotaApp (F.obj b)
  let B₁ := G.map₁ x₁ ◁ₜ G.iotaApp (F.obj b)
  let Bx₀ := G.map₁ x₀ ◁ₜ G.map₂ (F.iotaApp b)
  let Bx₁ := G.map₁ x₁ ◁ₜ G.map₂ (F.iotaApp b)
  let Cx₀ := G.chiApp x₀ (F.map₁ (𝟙 b))
  let Cx₁ := G.chiApp x₁ (F.map₁ (𝟙 b))
  let E₀ := G.map₂ (F.chiApp f (𝟙 b))
  let E₁ := G.map₂ (F.chiApp f' (𝟙 b))
  let r₀ := α_ Bx₀ Cx₀ E₀
  let r₁ := α_ Bx₁ Cx₁ E₁
  let bStage₀ := Bicategory.twoFactorComparisonIso (Iso.refl B₀) r₀
  let bStage₁ := Bicategory.twoFactorComparisonIso (Iso.refl B₁) r₁
  have hCore := Bicategory.threeFactorReassocNaturality bxN jN eN
  have hB := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl B₀) (Iso.refl B₁) r₀ r₁
    bN bN beforeN afterN (by simp) hCore
  have hA := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl A₀) (Iso.refl A₁) bStage₀ bStage₁
    aN aN (Bicategory.twoFactorNaturalityIso bN beforeN)
    (Bicategory.twoFactorNaturalityIso bN afterN) (by simp) hB
  simpa only [deltaCollapseN3, deltaCollapseN4,
    deltaCollapse_s3_innerIso,
    deltaCollapseStage4, deltaCollapseP3, deltaCollapseP4,
    aN, bN, bxN, jN, eN, bjN, beforeN, jeN, afterN,
    x₀, x₁, A₀, A₁, B₀, B₁, Bx₀, Bx₁, Cx₀, Cx₁, E₀, E₁,
    r₀, r₁, bStage₀, bStage₁,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, _root_.id] using hA

private lemma deltaCollapseStage5_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaCollapseN4 F G u).hom ≫
        ((deltaCollapseStage5 F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseStage5 F G f').hom) ≫
        (deltaCollapseN5 F G u).hom := by
  let w := G.map₂ (F.map₂ u)
  let aN := rUnitInvNat w
  let bN := G.iotaInterchange w
  let bxN := deltaCollapse_s3_bx F G u
  let jN := G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  let tailN := Bicategory.twoFactorNaturalityIso jN eN
  let beforeN := Bicategory.twoFactorNaturalityIso bN
    (Bicategory.twoFactorNaturalityIso bxN tailN)
  let bbxN := Bicategory.twoFactorNaturalityIso bN bxN
  let afterN := Bicategory.twoFactorNaturalityIso bbxN tailN
  let x₀ := F.map₁ f
  let x₁ := F.map₁ f'
  let A₀ := rUnit₂Inv (G.map₁ x₀)
  let A₁ := rUnit₂Inv (G.map₁ x₁)
  let B₀ := G.map₁ x₀ ◁ₜ G.iotaApp (F.obj b)
  let B₁ := G.map₁ x₁ ◁ₜ G.iotaApp (F.obj b)
  let Bx₀ := G.map₁ x₀ ◁ₜ G.map₂ (F.iotaApp b)
  let Bx₁ := G.map₁ x₁ ◁ₜ G.map₂ (F.iotaApp b)
  let Cx₀ := G.chiApp x₀ (F.map₁ (𝟙 b))
  let Cx₁ := G.chiApp x₁ (F.map₁ (𝟙 b))
  let E₀ := G.map₂ (F.chiApp f (𝟙 b))
  let E₁ := G.map₂ (F.chiApp f' (𝟙 b))
  let tail₀ := Cx₀ ≫ E₀
  let tail₁ := Cx₁ ≫ E₁
  let r₀ := (α_ B₀ Bx₀ tail₀).symm
  let r₁ := (α_ B₁ Bx₁ tail₁).symm
  have hCore := Bicategory.twoFactorNaturalityIso_assoc bN bxN tailN
  have hA := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl A₀) (Iso.refl A₁) r₀ r₁
    aN aN beforeN afterN (by simp) hCore
  simpa only [deltaCollapseN4, deltaCollapseN5,
    deltaCollapseStage5, deltaCollapseP4, deltaCollapseP5,
    aN, bN, bxN, jN, eN, tailN, beforeN, bbxN, afterN,
    x₀, x₁, A₀, A₁, B₀, B₁, Bx₀, Bx₁, Cx₀, Cx₁, E₀, E₁,
    tail₀, tail₁, r₀, r₁,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, _root_.id] using hA

private lemma deltaCollapseStage3_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaCollapseN2 F G u).hom ≫
        ((deltaCollapseStage3 F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseStage3 F G f').hom) ≫
        (deltaCollapseN3 F G u).hom := by
  let w := G.map₂ (F.map₂ u)
  let aN := rUnitInvNat w
  let bN := G.iotaInterchange w
  let cN := G.chiNatWhiskerRight (F.map₂ u) (𝟙 (F.obj b))
  let dN := G.mapSquare (F.iotaInterchange (F.map₂ u))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  let srcN := Bicategory.twoFactorNaturalityIso cN dN
  let tgtN := deltaCollapse_s3_innerIso F G u
  let beforeN := Bicategory.twoFactorNaturalityIso srcN eN
  let afterN := Bicategory.twoFactorNaturalityIso tgtN eN
  let x₀ := F.map₁ f
  let x₁ := F.map₁ f'
  let A₀ := rUnit₂Inv (G.map₁ x₀)
  let A₁ := rUnit₂Inv (G.map₁ x₁)
  let B₀ := G.map₁ x₀ ◁ₜ G.iotaApp (F.obj b)
  let B₁ := G.map₁ x₁ ◁ₜ G.iotaApp (F.obj b)
  let E₀ := G.map₂ (F.chiApp f (𝟙 b))
  let E₁ := G.map₂ (F.chiApp f' (𝟙 b))
  let inner₀ := deltaCollapse_s3_inner F G f
  let inner₁ := deltaCollapse_s3_inner F G f'
  let tailStage₀ := Bicategory.twoFactorComparisonIso inner₀ (Iso.refl E₀)
  let tailStage₁ := Bicategory.twoFactorComparisonIso inner₁ (Iso.refl E₁)
  let bStage₀ := Bicategory.twoFactorComparisonIso (Iso.refl B₀) tailStage₀
  let bStage₁ := Bicategory.twoFactorComparisonIso (Iso.refl B₁) tailStage₁
  have hCore := deltaCollapse_s3_naturality F G u
  have hTail := Bicategory.twoFactorNaturalityIso_congr
    inner₀ inner₁ (Iso.refl E₀) (Iso.refl E₁)
    srcN tgtN eN eN hCore (by simp)
  have hB := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl B₀) (Iso.refl B₁) tailStage₀ tailStage₁
    bN bN beforeN afterN (by simp) hTail
  have hA := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl A₀) (Iso.refl A₁) bStage₀ bStage₁
    aN aN (Bicategory.twoFactorNaturalityIso bN beforeN)
    (Bicategory.twoFactorNaturalityIso bN afterN) (by simp) hB
  simpa only [deltaCollapseN2, deltaCollapseN3,
    deltaCollapseStage3, deltaCollapseP2, deltaCollapseP3,
    deltaCollapse_s3_innerIso, deltaCollapse_s3_inner,
    aN, bN, cN, dN, eN, srcN, tgtN, beforeN, afterN,
    x₀, x₁, A₀, A₁, B₀, B₁, E₀, E₁,
    inner₀, inner₁, tailStage₀, tailStage₁, bStage₀, bStage₁,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, _root_.id] using hA

private lemma deltaCollapse_s6_face
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    whiskerLeftComp (G.map₁ (F.map₁ f)) (G.iotaApp (F.obj b))
      (G.map₂ (F.iotaApp b)) =
      comp'.map₂Iso (((λ_ (𝟙 (G.map₁ (F.map₁ f)))).symm.prod
          (Iso.refl ((G.iotaApp (F.obj b)) ≫
            (G.map₂ (F.iotaApp b)))))) ≪≫
        comp'.mapComp
          (a := (G.map₁ (F.map₁ f), 𝟙 (G.obj (F.obj b))))
          (b := (G.map₁ (F.map₁ f), G.map₁ (𝟙 (F.obj b))))
          (c := (G.map₁ (F.map₁ f), G.map₁ (F.map₁ (𝟙 b))))
          (𝟙 (G.map₁ (F.map₁ f)), G.iotaApp (F.obj b))
          (𝟙 (G.map₁ (F.map₁ f)), G.map₂ (F.iotaApp b)) := by
  rfl

private lemma deltaCollapseStage6_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaCollapseN5 F G u).hom ≫
        ((deltaCollapseStage6 F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseStage6 F G f').hom) ≫
        (deltaCollapseN6 F G u).hom := by
  let w := G.map₂ (F.map₂ u)
  let aN := rUnitInvNat w
  let bN := G.iotaInterchange w
  let bxN := deltaCollapse_s3_bx F G u
  let iN := (squareTensorRight (slideIota w)
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))).symm
  let jN := G.chiNatWhiskerRight (F.map₂ u) (F.map₁ (𝟙 b))
  let eN := G.mapSquare (F.chiNatWhiskerRight u (𝟙 b))
  let bbxN := Bicategory.twoFactorNaturalityIso bN bxN
  let tailN := Bicategory.twoFactorNaturalityIso jN eN
  let x₀ := F.map₁ f
  let x₁ := F.map₁ f'
  let A₀ := rUnit₂Inv (G.map₁ x₀)
  let A₁ := rUnit₂Inv (G.map₁ x₁)
  let p := G.iotaApp (F.obj b)
  let q := G.map₂ (F.iotaApp b)
  let Cx₀ := G.chiApp x₀ (F.map₁ (𝟙 b))
  let Cx₁ := G.chiApp x₁ (F.map₁ (𝟙 b))
  let E₀ := G.map₂ (F.chiApp f (𝟙 b))
  let E₁ := G.map₂ (F.chiApp f' (𝟙 b))
  let tail₀ := Cx₀ ≫ E₀
  let tail₁ := Cx₁ ≫ E₁
  let c₀ := (whiskerLeftComp (G.map₁ x₀) p q).symm
  let c₁ := (whiskerLeftComp (G.map₁ x₁) p q).symm
  let tailStage₀ := Bicategory.twoFactorComparisonIso c₀ (Iso.refl tail₀)
  let tailStage₁ := Bicategory.twoFactorComparisonIso c₁ (Iso.refl tail₁)
  have hCore := deltaWhiskerLeftComp_squareTensorRight_naturality w p q
  have hBx : bxN = (squareTensorRight (slideIota w) q).symm := by
    apply Iso.ext
    dsimp only [bxN, deltaCollapse_s3_bx,
      deltaCollapse_s3_unitSlide, squareTensorLeft,
      squareTensorRight, slideIota,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
    simp only [Iso.trans_hom, Category.assoc]
    rfl
  have hCore' :
      bbxN.hom ≫
          (c₀.hom ▷
            (G.map₂ (F.map₂ u) ▷ₜ G.map₁ (F.map₁ (𝟙 b)))) =
        ((w ▷ₜ 𝟙 (G.obj (F.obj b))) ◁ c₁.hom) ≫ iN.hom := by
    simpa only [bbxN, bN, hBx, c₀, c₁, iN, w, p, q,
      TrihomData.iotaInterchange] using hCore
  set_option backward.isDefEq.respectTransparency false in
    have hTail := Bicategory.twoFactorNaturalityIso_congr
      c₀ c₁ (Iso.refl tail₀) (Iso.refl tail₁)
      bbxN iN tailN tailN hCore' (by simp)
  have hA := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl A₀) (Iso.refl A₁) tailStage₀ tailStage₁
    aN aN (Bicategory.twoFactorNaturalityIso bbxN tailN)
    (Bicategory.twoFactorNaturalityIso iN tailN) (by simp) hTail
  simpa only [deltaCollapseN5, deltaCollapseN6,
    deltaCollapseStage6, deltaCollapseP5, deltaCollapseP6,
    aN, bN, bxN, iN, jN, eN, bbxN, tailN,
    x₀, x₁, A₀, A₁, p, q, Cx₀, Cx₁, E₀, E₁,
    tail₀, tail₁, c₀, c₁, tailStage₀, tailStage₁,
    Bicategory.twoFactorComparisonIso, Iso.trans_hom, Iso.refl_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, _root_.id] using hA

private lemma deltaCollapseStage1_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaAfterGNat F G u).hom ≫
        ((deltaCollapseStage1 F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseStage1 F G f').hom) ≫
        (deltaCollapseN1 F G u).hom := by
  dsimp only [deltaAfterGNat, deltaHeadIso, deltaTailNat,
    deltaTgtNatIsoData, deltaCollapseN1,
    deltaCollapseStage1, deltaCollapseP1,
    deltaTail, TrihomData.deltaTgt]
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  dsimp only [bicategoricalIso, BicategoricalCoherence.iso]
  simp only [_root_.id]
  dsimp
  simp only [Iso.trans_hom, Iso.refl_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Bicategory.id_whiskerRight, Category.comp_id, Category.assoc]
  bicategory

private lemma deltaCollapseStage7_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaCollapseN6 F G u).hom ≫
        ((deltaCollapseStage7 F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseStage7 F G f').hom) ≫
        (deltaCompTgtExpandedNatRaw F G u).hom := by
  dsimp only [deltaCollapseN6, deltaCollapseStage7,
    deltaCollapseP6, deltaCompTgtExpanded,
    deltaCompTgtExpandedNatRaw]
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  dsimp only [bicategoricalIso, BicategoricalCoherence.iso]
  simp only [_root_.id]
  simp only [Iso.refl_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id, Category.assoc]
  bicategory

private lemma deltaCollapseRaw_hom (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (deltaCollapseRaw F G f).hom =
      ((((((deltaCollapseStage1 F G f).hom ≫
        (deltaCollapseStage2 F G f).hom) ≫
        (deltaCollapseStage3 F G f).hom) ≫
        (deltaCollapseStage4 F G f).hom) ≫
        (deltaCollapseStage5 F G f).hom) ≫
        (deltaCollapseStage6 F G f).hom) ≫
        (deltaCollapseStage7 F G f).hom := by
  let x := F.map₁ f
  let A := rUnit₂Inv (G.map₁ x)
  let B := G.map₁ x ◁ₜ G.iotaApp (F.obj b)
  let C := G.chiApp x (𝟙 (F.obj b))
  let D := G.map₂ (x ◁ₜ F.iotaApp b)
  let E := G.map₂ (F.chiApp f (𝟙 b))
  let Bx := G.map₁ x ◁ₜ G.map₂ (F.iotaApp b)
  let Cx := G.chiApp x (F.map₁ (𝟙 b))
  let BK := G.map₁ x ◁ₜ
    (G.iotaApp (F.obj b) ≫ G.map₂ (F.iotaApp b))
  let P0 := G.deltaTgt x ≫ deltaTail F G f
  let P1 := A ≫ (B ≫ (C ≫ (D ≫ E)))
  let P6 := A ≫ (BK ≫ (Cx ≫ E))
  let P7 := A ≫ BK ≫ Cx ≫ E
  let Q := deltaCompTgtExpanded F G f
  let s1Lit : P0 ≅ P1 := by
    dsimp only [P0, P1, deltaTail, TrihomData.deltaTgt]
    exact bicategoricalIso _ _
  let s7Lit : P6 ≅ P7 := by
    dsimp only [P6, P7]
    exact bicategoricalIso _ _
  let finalLit : P7 ≅ Q := by
    dsimp only [P7, Q, deltaCompTgtExpanded, A, BK, Cx, E, x]
    exact Iso.refl _
  let s1 := deltaCollapseStage1 F G f
  let s2 := deltaCollapseStage2 F G f
  let s3 := deltaCollapseStage3 F G f
  let s4 := deltaCollapseStage4 F G f
  let s5 := deltaCollapseStage5 F G f
  let s6 := deltaCollapseStage6 F G f
  let s7 := deltaCollapseStage7 F G f
  let endLit := s7Lit.hom ≫ finalLit.hom
  let prefixLit := (((((s1Lit.hom ≫ s2.hom) ≫ s3.hom) ≫
    s4.hom) ≫ s5.hom) ≫ s6.hom)
  let prefixNamed := (((((s1.hom ≫ s2.hom) ≫ s3.hom) ≫
    s4.hom) ≫ s5.hom) ≫ s6.hom)
  have hDirect : (deltaCollapseRaw F G f).hom = prefixLit ≫ endLit := by
    dsimp only [deltaCollapseRaw, prefixLit, endLit, s1Lit, s7Lit,
      finalLit, s2, s3, s4, s5, s6,
      deltaCollapseStage2, deltaCollapseStage3, deltaCollapseStage4,
      deltaCollapseStage5, deltaCollapseStage6,
      deltaCollapseP1, deltaCollapseP2, deltaCollapseP3,
      deltaCollapseP4, deltaCollapseP5, deltaCollapseP6,
      P0, P1, P6, P7, Q, x, A, B, C, D, E, Bx, Cx, BK,
      deltaTail, deltaCompTgtExpanded,
      bicategoricalIso, BicategoricalCoherence.iso]
    simp only [_root_.id, Iso.trans_hom, Iso.refl_hom,
      Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.comp_id, Category.assoc]
    dsimp
    simp only [Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Category.comp_id, Category.assoc]
  have hS1 : s1Lit.hom = s1.hom := by
    dsimp only [s1Lit, s1, deltaCollapseStage1, P0, P1,
      deltaCollapseP1, deltaTail, TrihomData.deltaTgt,
      bicategoricalIso, BicategoricalCoherence.iso]
  have hEnd : endLit = s7.hom := by
    dsimp only [endLit, s7Lit, finalLit, s7,
      deltaCollapseStage7, P6, P7, Q, deltaCollapseP6,
      deltaCompTgtExpanded, A, BK, Cx, E, x,
      bicategoricalIso, BicategoricalCoherence.iso]
    simp only [_root_.id, Iso.refl_hom, Category.comp_id]
  have hS1Ctx := congrArg
    (fun z => (((((z ≫ s2.hom) ≫ s3.hom) ≫ s4.hom) ≫
      s5.hom) ≫ s6.hom) ≫ endLit) hS1
  have hEndCtx := congrArg (fun z => prefixNamed ≫ z) hEnd
  calc
    _ = prefixLit ≫ endLit := hDirect
    _ = prefixNamed ≫ endLit := hS1Ctx
    _ = prefixNamed ≫ s7.hom := hEndCtx
    _ = _ := rfl

private lemma deltaCollapseRaw_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    (deltaAfterGNat F G u).hom ≫
        ((deltaCollapseRaw F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) =
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseRaw F G f').hom) ≫
        (deltaCompTgtExpandedNatRaw F G u).hom := by
  let s1₀ := deltaCollapseStage1 F G f
  let s1₁ := deltaCollapseStage1 F G f'
  let s2₀ := deltaCollapseStage2 F G f
  let s2₁ := deltaCollapseStage2 F G f'
  let s3₀ := deltaCollapseStage3 F G f
  let s3₁ := deltaCollapseStage3 F G f'
  let s4₀ := deltaCollapseStage4 F G f
  let s4₁ := deltaCollapseStage4 F G f'
  let s5₀ := deltaCollapseStage5 F G f
  let s5₁ := deltaCollapseStage5 F G f'
  let s6₀ := deltaCollapseStage6 F G f
  let s6₁ := deltaCollapseStage6 F G f'
  let s7₀ := deltaCollapseStage7 F G f
  let s7₁ := deltaCollapseStage7 F G f'
  let first₀ := ((s1₀.hom ≫ s2₀.hom) ≫ s3₀.hom) ≫ s4₀.hom
  let first₁ := ((s1₁.hom ≫ s2₁.hom) ≫ s3₁.hom) ≫ s4₁.hom
  let last₀ := (s5₀.hom ≫ s6₀.hom) ≫ s7₀.hom
  let last₁ := (s5₁.hom ≫ s6₁.hom) ≫ s7₁.hom
  have hFirst := Bicategory.fourStepNaturality
    (nA := (deltaAfterGNat F G u).hom)
    (nB := (deltaCollapseN1 F G u).hom)
    (nC := (deltaCollapseN2 F G u).hom)
    (nD := (deltaCollapseN3 F G u).hom)
    (nE := (deltaCollapseN4 F G u).hom)
    (i₀ := s1₀.hom) (i₁ := s1₁.hom)
    (j₀ := s2₀.hom) (j₁ := s2₁.hom)
    (k₀ := s3₀.hom) (k₁ := s3₁.hom)
    (l₀ := s4₀.hom) (l₁ := s4₁.hom)
    (deltaCollapseStage1_naturality F G u)
    (deltaCollapseStage2_naturality F G u)
    (deltaCollapseStage3_naturality F G u)
    (deltaCollapseStage4_naturality F G u)
  have hLast := Bicategory.threeStepNaturality
    (nA := (deltaCollapseN4 F G u).hom)
    (nB := (deltaCollapseN5 F G u).hom)
    (nC := (deltaCollapseN6 F G u).hom)
    (nD := (deltaCompTgtExpandedNatRaw F G u).hom)
    (i₀ := s5₀.hom) (i₁ := s5₁.hom)
    (j₀ := s6₀.hom) (j₁ := s6₁.hom)
    (k₀ := s7₀.hom) (k₁ := s7₁.hom)
    (deltaCollapseStage5_naturality F G u)
    (deltaCollapseStage6_naturality F G u)
    (deltaCollapseStage7_naturality F G u)
  have h := Bicategory.twoStepNaturality
    (nA := (deltaAfterGNat F G u).hom)
    (nB := (deltaCollapseN4 F G u).hom)
    (nC := (deltaCompTgtExpandedNatRaw F G u).hom)
    (i₀ := first₀) (i₁ := first₁)
    (j₀ := last₀) (j₁ := last₁) hFirst hLast
  rw [deltaCollapseRaw_hom F G f, deltaCollapseRaw_hom F G f']
  simpa only [s1₀, s1₁, s2₀, s2₁,
    s3₀, s3₁, s4₀, s4₁, s5₀, s5₁, s6₀, s6₁, s7₀, s7₁,
    first₀, first₁, last₀, last₁, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the collapse stage after transport to the composite target. -/
private lemma deltaCollapse_naturality
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (deltaAfterGNat F G u).hom ≫
        ((deltaCollapse F G f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b)) =
      (K.map₂ u ◁ (deltaCollapse F G f').hom) ≫ K.deltaTgtNat u := by
  dsimp only
  let K := TrihomData.comp F.toTrihomData G.toTrihomData
  have hRaw := deltaCollapseRaw_naturality F G u
  have hStage₀ := deltaCollapse_hom_heq_raw F G f
  have hStage₁ := deltaCollapse_hom_heq_raw F G f'
  have hNat := compDeltaTgtNat_hom_heq_raw F G u
  have hHead : HEq (K.map₂ u) (G.map₂ (F.map₂ u)) := by
    dsimp only [K, TrihomData.comp_map₂]
    exact HEq.rfl
  have hMap : HEq (K.map₂ (u ▷ₜ 𝟙 b))
      (G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) := by
    dsimp only [K, TrihomData.comp_map₂]
    exact HEq.rfl
  have hTgt₀ : K.deltaTgt f = deltaCompTgtExpanded F G f :=
    compDeltaTgt_eq_expanded F G f
  have hTgt₁ : K.deltaTgt f' = deltaCompTgtExpanded F G f' :=
    compDeltaTgt_eq_expanded F G f'
  let P := G.deltaTgt (F.map₁ f) ≫ deltaTail F G f
  let P' := G.deltaTgt (F.map₁ f') ≫ deltaTail F G f'
  have hBefore : HEq (K.map₂ u ≫ P') (G.map₂ (F.map₂ u) ≫ P') :=
    heq_of_eq (congrArg (fun z => z ≫ P') (eq_of_heq hHead))
  have hFactored : HEq (P ≫ K.map₂ (u ▷ₜ 𝟙 b))
      (P ≫ G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) :=
    heq_of_eq (congrArg (fun z => P ≫ z) (eq_of_heq hMap))
  have hNatSrc : HEq (K.map₂ u ≫ K.deltaTgt f')
      (G.map₂ (F.map₂ u) ≫ deltaCompTgtExpanded F G f') :=
    heq_of_eq (congrArg₂ (· ≫ ·) (eq_of_heq hHead) hTgt₁)
  have hNatTgt : HEq (K.deltaTgt f ≫ K.map₂ (u ▷ₜ 𝟙 b))
      (deltaCompTgtExpanded F G f ≫
        G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) :=
    heq_of_eq (congrArg₂ (· ≫ ·) hTgt₀ (eq_of_heq hMap))
  have hStageRight : HEq
      ((deltaCollapse F G f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b))
      ((deltaCollapseRaw F G f).hom ▷
        G.map₂ (F.map₂ (u ▷ₜ 𝟙 b))) := by
    apply Bicategory.whiskerRightCell_heq rfl rfl rfl
    · exact HEq.rfl
    · exact heq_of_eq hTgt₀
    · exact hStage₀
    · exact hMap
  have hStageLeft : HEq
      (K.map₂ u ◁ (deltaCollapse F G f').hom)
      (G.map₂ (F.map₂ u) ◁ (deltaCollapseRaw F G f').hom) := by
    apply Bicategory.whiskerLeftCell_heq rfl rfl rfl
    · exact hHead
    · exact HEq.rfl
    · exact heq_of_eq hTgt₁
    · exact hStage₁
  have hLeft : HEq
      ((deltaAfterGNat F G u).hom ≫
        ((deltaCollapse F G f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b)))
      ((deltaAfterGNat F G u).hom ≫
        ((deltaCollapseRaw F G f).hom ▷
          G.map₂ (F.map₂ (u ▷ₜ 𝟙 b)))) := by
    exact CategoryTheory.heq_comp rfl (eq_of_heq hFactored)
      (eq_of_heq hNatTgt) HEq.rfl hStageRight
  have hRight : HEq
      ((K.map₂ u ◁ (deltaCollapse F G f').hom) ≫ K.deltaTgtNat u)
      ((G.map₂ (F.map₂ u) ◁ (deltaCollapseRaw F G f').hom) ≫
        (deltaCompTgtExpandedNatRaw F G u).hom) := by
    exact CategoryTheory.heq_comp (eq_of_heq hBefore) (eq_of_heq hNatSrc)
      (eq_of_heq hNatTgt) hStageLeft hNat
  apply eq_of_heq
  exact hLeft.trans ((heq_of_eq hRaw).trans hRight.symm)

/-- `compDelta` is the four-stage prefix followed by the collapse stage. -/
private lemma compDelta_hom (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} (f : a ⟶ b) :
    (compDelta F G f).hom =
      (((((deltaExpand F G f).hom ≫ (deltaMapF F G f).hom) ≫
        (deltaSplit F G f).hom) ≫ (deltaMapG F G f).hom) ≫
        (deltaCollapse F G f).hom) := by
  change (compDelta F G f).hom =
    ((((deltaExpand F G f ≪≫ deltaMapF F G f) ≪≫ deltaSplit F G f) ≪≫
      deltaMapG F G f) ≪≫ deltaCollapse F G f).hom
  dsimp only [compDelta, deltaExpand, deltaMapF, deltaSplit, deltaMapG,
    deltaCollapse, deltaCollapseRaw, deltaTail]
  simp only [TrihomData.comp_obj, TrihomData.comp_map₁]
  set_option backward.isDefEq.respectTransparency false in
    rfl

/-- Naturality of the composite right-unit modification `δ^{G∘F}`. -/
public theorem compDelta_naturality (F : TrihomCells S T) (G : TrihomCells T U)
    {a b : S} {f f' : a ⟶ b} (u : f ⟶ f') :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (K.map₂ u ◁ (compDelta F G f').hom) ≫ K.deltaTgtNat u =
      K.deltaSrcNat u ≫ (compDelta F G f).hom ▷ K.map₂ (u ▷ₜ 𝟙 b) := by
  dsimp only
  symm
  rw [compDelta_hom F G f, compDelta_hom F G f']
  exact Bicategory.twoStepNaturality
    (nA := (TrihomData.comp F.toTrihomData G.toTrihomData).deltaSrcNat u)
    (nB := (deltaAfterGNat F G u).hom)
    (nC := (TrihomData.comp F.toTrihomData G.toTrihomData).deltaTgtNat u)
    (i₀ := ((((deltaExpand F G f).hom ≫ (deltaMapF F G f).hom) ≫
      (deltaSplit F G f).hom) ≫ (deltaMapG F G f).hom))
    (i₁ := ((((deltaExpand F G f').hom ≫ (deltaMapF F G f').hom) ≫
      (deltaSplit F G f').hom) ≫ (deltaMapG F G f').hom))
    (j₀ := (deltaCollapse F G f).hom)
    (j₁ := (deltaCollapse F G f').hom)
    (prefixNaturality F G u) (deltaCollapse_naturality F G u)

end TrihomCells

end Tricategory

end CategoryTheory
