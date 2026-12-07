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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.Data
public import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Cells
import MathlibExt.CategoryTheory.Tricategory.Tactic.Coherence
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality

/-!
# Trihomomorphism composition — omega

Gurski *An algebraic theory of tricategories*, Section 4.1 Proposition 4.1.1.

Composite associativity comparison `ω^{G∘F}` for trihomomorphisms.

For `K = comp F G`, `K.omegaSrc f g h` expands (by whisker distribution,
`G.chiNatWhiskerRight`, and `G.mapComp₃`) to a `G`-prefix followed by
`G.map₂ (F.omegaSrc f g h)`; applying `G.map₃Iso (F.omega f g h)` and splitting
gives the `G`-prefix followed by the factors of `G.map₂ (F.omegaTgt f g h)`;
`G.omega` at `(F.map₁ f, F.map₁ g, F.map₁ h)` converts the prefix, and
`G.chiNatWhiskerLeft` plus whisker undistribution collapses to `K.omegaTgt`.
Only bicategorical coherence is used beyond the given modification data.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData TricategoryCells
open Tricategory.TrihomData
open scoped Pseudofunctor.StrongTrans

namespace Tricategory

namespace TrihomCells

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]

/-- `G`-prefix of the composite `ω` source: the two `χ^G` factors that survive
after sliding `G.map₂ (F.chiApp f g)` past `G.chiApp` by `χ^G`-naturality.

Public since it appears in the endpoints of the shared stage `compOmegaExpand`. -/
public abbrev omegaPrefixSrc (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
    G.map₁ ((F.map₁ f ≫ F.map₁ g) ≫ F.map₁ h) :=
  (G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)) ≫
    G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)

/-- `G`-prefix of the composite `ω` target: `G.omegaTgt` at the `F`-images.

Public since it appears in the endpoints of the shared stages `compOmegaMiddle`
and `compOmegaCollapse`. -/
public abbrev omegaPrefixTgt (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((G.map₁ (F.map₁ f) ≫ G.map₁ (F.map₁ g)) ≫ G.map₁ (F.map₁ h)) ⟶
    G.map₁ (F.map₁ f ≫ (F.map₁ g ≫ F.map₁ h)) :=
  α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h)) ≫
    ((G.map₁ (F.map₁ f) ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)) ≫
      G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h))

/-- Expands the composite `ω` source pasting `K.omegaSrc f g h` for
`K = comp F G` to isolate `G` applied to `F.omegaSrc f g h` after the
`χ^G`-prefix `omegaPrefixSrc`. This Iso is the exact first stage used in
`compOmega`, factored out as a shared definition for omega naturality. -/
public def compOmegaExpand (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) := by
  have hSrc : (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h =
      ((G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g)) ▷ₜ
        G.map₁ (F.map₁ h)) ≫
        ((G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
          G.map₂ (F.chiApp (f ≫ g) h)) ≫
        G.map₂ (F.map₂ (α_ₜ f g h))) := by
    simp only [TrihomData.omegaSrc, TrihomData.comp_chiApp, TrihomData.comp_map₁,
      TrihomData.comp_map₂]
    rfl
  rw [hSrc]
  let t₁ := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let m₁ := G.map₂ (F.chiApp f g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂ := G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h)
  let g₂' := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let n₁ := G.map₂ (F.chiApp f g ▷ₜ F.map₁ h)
  let m₂ := G.map₂ (F.chiApp (f ≫ g) h)
  let m₃ := G.map₂ (F.map₂ (α_ₜ f g h))
  -- Step 1: distribute `▷ₜ` over `≫`, then reassociate.
  have s₁ : (((G.chiApp (F.map₁ f) (F.map₁ g) ≫ G.map₂ (F.chiApp f g)) ▷ₜ
      G.map₁ (F.map₁ h)) ≫
      ((G.chiApp (F.map₁ (f ≫ g)) (F.map₁ h) ≫
        G.map₂ (F.chiApp (f ≫ g) h)) ≫
      G.map₂ (F.map₂ (α_ₜ f g h)))) ≅
      ((t₁ ≫ m₁) ≫ (g₂ ≫ m₂)) ≫ m₃ :=
    twoFactorComparisonIso
      (whiskerRightComp (G.chiApp (F.map₁ f) (F.map₁ g))
        (G.map₂ (F.chiApp f g)) (G.map₁ (F.map₁ h)))
      (Iso.refl _) ≪≫
    (α_ (t₁ ≫ m₁) (g₂ ≫ m₂) m₃).symm
  -- Step 2: slide `G.map₂ (F.chiApp f g)` past `G.chiApp` by `χ^G`-naturality.
  have s₂ : ((t₁ ≫ m₁) ≫ (g₂ ≫ m₂)) ≫ m₃ ≅
      (t₁ ≫ g₂') ≫ (n₁ ≫ (m₂ ≫ m₃)) := by
    refine bicategoricalIso _ _ ≪≫
      whiskerLeftIso t₁
        (whiskerRightIso (G.chiNatWhiskerRight (F.chiApp f g) (F.map₁ h))
          (m₂ ≫ m₃)) ≪≫
      bicategoricalIso _ _
  -- Step 3: merge the three `G.map₂` factors into `G.map₂ (F.omegaSrc f g h)`.
  have s₃ : (t₁ ≫ g₂') ≫ (n₁ ≫ (m₂ ≫ m₃)) ≅
      omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) :=
    whiskerLeftIso (t₁ ≫ g₂')
      (G.mapComp₃ (F.chiApp f g ▷ₜ F.map₁ h)
        (F.chiApp (f ≫ g) h) (F.map₂ (α_ₜ f g h))).symm
  exact s₁ ≪≫ s₂ ≪≫ s₃

/-- Middle stage of `compOmega`: apply `F.omega`, split the `G`-image of
`F.omegaTgt`, reassociate, and convert the `G`-prefix by `G.omega`. -/
public def compOmegaMiddle (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaSrc f g h) ≅
      omegaPrefixTgt F G f g h ≫
        (G.map₂ ((F.map₁ f ◁ₜ F.chiApp g h)) ≫
          G.map₂ (F.chiApp f (g ≫ h))) := by
  let P := omegaPrefixSrc F G f g h
  let P' := omegaPrefixTgt F G f g h
  let t₁ := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂' := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let aG := G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))
  let q₂ := G.map₂ ((F.map₁ f) ◁ₜ F.chiApp g h)
  let q₃ := G.map₂ (F.chiApp f (g ≫ h))
  -- Step 4: apply `F.omega` under `G.map₂`.
  have s₄ : P ≫ G.map₂ (F.omegaSrc f g h) ≅ P ≫ G.map₂ (F.omegaTgt f g h) :=
    whiskerLeftIso P (G.map₃Iso (F.omega f g h))
  -- Step 5: split `G.map₂ (F.omegaTgt f g h)` into three factors.
  have s₅ : P ≫ G.map₂ (F.omegaTgt f g h) ≅ P ≫ (aG ≫ (q₂ ≫ q₃)) :=
    whiskerLeftIso P
      (G.mapComp₃ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))
        ((F.map₁ f) ◁ₜ F.chiApp g h) (F.chiApp f (g ≫ h)))
  -- Step 6: reassociate to expose the `G.omegaSrc` prefix.
  have s₆ : P ≫ (aG ≫ (q₂ ≫ q₃)) ≅ (P ≫ aG) ≫ (q₂ ≫ q₃) :=
    (α_ P aG (q₂ ≫ q₃)).symm
  -- Step 7: reassociate the prefix to `G.omegaSrc` shape, then convert it
  -- by `G.omega` at the `F`-images.
  have s₇ : (P ≫ aG) ≫ (q₂ ≫ q₃) ≅ P' ≫ (q₂ ≫ q₃) :=
    twoFactorComparisonIso
      ((α_ t₁ g₂' aG) ≪≫ G.omega (F.map₁ f) (F.map₁ g) (F.map₁ h))
      (Iso.refl _)
  exact s₄ ≪≫ s₅ ≪≫ s₆ ≪≫ s₇

/-- The part of `compOmegaMiddle` after applying the mapped `F.omega`.

This retains the true vertical order: split the mapped target, reassociate,
then apply `G.omega`. -/
public def compOmegaMiddleAfterFOmega
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaTgt f g h) ≅
      omegaPrefixTgt F G f g h ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) := by
  let P := omegaPrefixSrc F G f g h
  let t₁ := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂' := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let aG := G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))
  let q₂ := G.map₂ (F.map₁ f ◁ₜ F.chiApp g h)
  let q₃ := G.map₂ (F.chiApp f (g ≫ h))
  let s₅ := whiskerLeftIso P
    (G.mapComp₃ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))
      (F.map₁ f ◁ₜ F.chiApp g h) (F.chiApp f (g ≫ h)))
  let s₆ := (α_ P aG (q₂ ≫ q₃)).symm
  let s₇ := twoFactorComparisonIso
    ((α_ t₁ g₂' aG) ≪≫ G.omega (F.map₁ f) (F.map₁ g) (F.map₁ h))
    (Iso.refl (q₂ ≫ q₃))
  exact s₅ ≪≫ s₆ ≪≫ s₇

/-- `compOmegaMiddle` is the mapped `F.omega` stage followed by its remaining
formation and `G.omega` stages. -/
public theorem compOmegaMiddle_eq_after_fomega
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    compOmegaMiddle F G f g h =
      whiskerLeftIso (omegaPrefixSrc F G f g h)
          (G.map₃Iso (F.omega f g h)) ≪≫
        compOmegaMiddleAfterFOmega F G f g h := by
  unfold compOmegaMiddle compOmegaMiddleAfterFOmega
  rfl

/-- Formation before the final `G.omega` inside `compOmegaMiddle`. -/
public def compOmegaMiddleBeforeGOmega
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixSrc F G f g h ≫ G.map₂ (F.omegaTgt f g h) ≅
      G.omegaSrc (F.map₁ f) (F.map₁ g) (F.map₁ h) ≫
        (G.map₂ (F.map₁ f ◁ₜ F.chiApp g h) ≫
          G.map₂ (F.chiApp f (g ≫ h))) := by
  let P := omegaPrefixSrc F G f g h
  let t₁ := G.chiApp (F.map₁ f) (F.map₁ g) ▷ₜ G.map₁ (F.map₁ h)
  let g₂' := G.chiApp (F.map₁ f ≫ F.map₁ g) (F.map₁ h)
  let aG := G.map₂ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))
  let q₂ := G.map₂ (F.map₁ f ◁ₜ F.chiApp g h)
  let q₃ := G.map₂ (F.chiApp f (g ≫ h))
  let s₅ := whiskerLeftIso P
    (G.mapComp₃ (α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h))
      (F.map₁ f ◁ₜ F.chiApp g h) (F.chiApp f (g ≫ h)))
  let s₆ := (α_ P aG (q₂ ≫ q₃)).symm
  let s₇Form := twoFactorComparisonIso (α_ t₁ g₂' aG)
    (Iso.refl (q₂ ≫ q₃))
  exact s₅ ≪≫ s₆ ≪≫ s₇Form

/-- The final `G.omega` stage inside `compOmegaMiddle`. -/
public def compOmegaMiddleGOmega
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :=
  let q₂ := G.map₂ (F.map₁ f ◁ₜ F.chiApp g h)
  let q₃ := G.map₂ (F.chiApp f (g ≫ h))
  whiskerRightIso (G.omega (F.map₁ f) (F.map₁ g) (F.map₁ h))
    (q₂ ≫ q₃)

/-- After the mapped `F.omega`, the remaining middle stage is formation
followed by the final `G.omega`. -/
public theorem compOmegaMiddleAfterFOmega_eq_before_gomega
    (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    compOmegaMiddleAfterFOmega F G f g h =
      compOmegaMiddleBeforeGOmega F G f g h ≪≫
        compOmegaMiddleGOmega F G f g h := by
  apply Iso.ext
  unfold compOmegaMiddleAfterFOmega compOmegaMiddleBeforeGOmega
    compOmegaMiddleGOmega
  dsimp only
  simp only [Iso.trans_hom, twoFactorComparisonIso,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    whiskerLeft_id, Category.comp_id, comp_whiskerRight,
    Category.assoc]

/-- Collapses the middle pasting to the composite `ω` target `K.omegaTgt`:
reassociate, slide `G.chiApp` past by `(G.chiNatWhiskerLeft).symm`, and
undistribute the left whisker. -/
public def compOmegaCollapse (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    omegaPrefixTgt F G f g h ≫
        (G.map₂ ((F.map₁ f ◁ₜ F.chiApp g h)) ≫
          G.map₂ (F.chiApp f (g ≫ h))) ≅
      (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h := by
  have hTgt : (α_ₜ (G.map₁ (F.map₁ f)) (G.map₁ (F.map₁ g)) (G.map₁ (F.map₁ h)) ≫
      ((G.map₁ (F.map₁ f) ◁ₜ
        (G.chiApp (F.map₁ g) (F.map₁ h) ≫ G.map₂ (F.chiApp g h))) ≫
      (G.chiApp (F.map₁ f) (F.map₁ (g ≫ h)) ≫
        G.map₂ (F.chiApp f (g ≫ h))))) =
      (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h := by
    simp only [TrihomData.omegaTgt, TrihomData.comp_chiApp, TrihomData.comp_map₁]
    rfl
  rw [← hTgt]
  let A := G.map₁ (F.map₁ f)
  let B := G.map₁ (F.map₁ g)
  let C := G.map₁ (F.map₁ h)
  let aABC := α_ₜ A B C
  let wL := A ◁ₜ G.chiApp (F.map₁ g) (F.map₁ h)
  let gA := G.chiApp (F.map₁ f) (F.map₁ g ≫ F.map₁ h)
  let q₂ := G.map₂ ((F.map₁ f) ◁ₜ F.chiApp g h)
  let q₃ := G.map₂ (F.chiApp f (g ≫ h))
  let gF := G.chiApp (F.map₁ f) (F.map₁ (g ≫ h))
  let mF := G.map₂ (F.chiApp g h)
  -- Step 8: reassociate to expose `G.chiApp` applied to the tail.
  have s₈ : omegaPrefixTgt F G f g h ≫ (q₂ ≫ q₃) ≅
      aABC ≫ (wL ≫ (gA ≫ (q₂ ≫ q₃))) :=
    (α_ aABC (wL ≫ gA) (q₂ ≫ q₃)) ≪≫
      whiskerLeftIso aABC (α_ wL gA (q₂ ≫ q₃))
  -- Step 9: slide by `(G.chiNatWhiskerLeft).symm`.
  have s₉ : aABC ≫ (wL ≫ (gA ≫ (q₂ ≫ q₃))) ≅
      aABC ≫ (wL ≫ ((A ◁ₜ mF) ≫ (gF ≫ q₃))) :=
    whiskerLeftIso aABC
      (whiskerLeftIso wL
        ((α_ gA q₂ q₃).symm ≪≫
          whiskerRightIso
            (G.chiNatWhiskerLeft (F.map₁ f) (F.chiApp g h)).symm q₃ ≪≫
          α_ (A ◁ₜ mF) gF q₃))
  -- Step 10: reassociate, then undistribute the left whisker.
  have s₁₀ : aABC ≫ (wL ≫ ((A ◁ₜ mF) ≫ (gF ≫ q₃))) ≅
      aABC ≫ ((A ◁ₜ (G.chiApp (F.map₁ g) (F.map₁ h) ≫ G.map₂ (F.chiApp g h))) ≫
      (gF ≫ q₃)) :=
    whiskerLeftIso aABC
      ((α_ wL (A ◁ₜ mF) (gF ≫ q₃)).symm ≪≫
        twoFactorComparisonIso
          (whiskerLeftComp A (G.chiApp (F.map₁ g) (F.map₁ h))
            (G.map₂ (F.chiApp g h))).symm
          (Iso.refl _))
  exact s₈ ≪≫ s₉ ≪≫ s₁₀

/-- Composite `ω` for `G ∘ F`, oriented `K.omegaSrc f g h ⟶ K.omegaTgt f g h`. -/
def compOmega (F : TrihomCells S T) (G : TrihomCells T U)
    {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h ≅
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h :=
  (compOmegaExpand F G f g h) ≪≫
    (compOmegaMiddle F G f g h) ≪≫
    (compOmegaCollapse F G f g h)

end TrihomCells

end Tricategory

end CategoryTheory
