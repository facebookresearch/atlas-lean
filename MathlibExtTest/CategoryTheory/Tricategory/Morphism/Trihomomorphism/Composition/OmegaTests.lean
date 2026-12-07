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

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.OmegaNaturality

/-!
# Trihomomorphism composition omega tests

Clients of the composite `ω` comparisons on arbitrary tricategory data: the
three comparisons `compOmegaExpand`, `compOmegaMiddle` and `compOmegaCollapse`,
the assembled `compOmega`, and the two factorisations of the middle comparison
through `F.omega` and through `G.omega`.

Gurski *An algebraic theory of tricategories*, Section 4.1 Proposition 4.1.1.
-/

namespace CategoryTheory.Tricategory.TrihomCells.CompOmegaTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Tricategory
open TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
variable {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
variable {U : Type u₃} [TricategoryData.{x₃, w₃, v₃, u₃} U]
variable (F : TrihomCells S T) (G : TrihomCells T U)
variable {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)

/-! ## Expand: composite source to `G`-prefix plus `G` of `F.omegaSrc` -/

example : (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h ≅
    omegaPrefixSrc F G f g h ≫
      G.toTrihomData.map₂ (F.toTrihomData.omegaSrc f g h) :=
  compOmegaExpand F G f g h

/-! ## Middle: apply `F.omega`, convert the `G`-prefix by `G.omega` -/

example : omegaPrefixSrc F G f g h ≫
      G.toTrihomData.map₂ (F.toTrihomData.omegaSrc f g h) ≅
    omegaPrefixTgt F G f g h ≫
      (G.toTrihomData.map₂
        ((F.toTrihomData.map₁ f) ◁ₜ F.toTrihomData.chiApp g h) ≫
        G.toTrihomData.map₂ (F.toTrihomData.chiApp f (g ≫ h))) :=
  compOmegaMiddle F G f g h

example : omegaPrefixSrc F G f g h ≫
      G.toTrihomData.map₂ (F.toTrihomData.omegaTgt f g h) ≅
    omegaPrefixTgt F G f g h ≫
      (G.toTrihomData.map₂
        (F.toTrihomData.map₁ f ◁ₜ F.toTrihomData.chiApp g h) ≫
        G.toTrihomData.map₂ (F.toTrihomData.chiApp f (g ≫ h))) :=
  compOmegaMiddleAfterFOmega F G f g h

example :
    let P := omegaPrefixSrc F G f g h
    let q₂ := G.toTrihomData.map₂
      (F.toTrihomData.map₁ f ◁ₜ F.toTrihomData.chiApp g h)
    let q₃ := G.toTrihomData.map₂ (F.toTrihomData.chiApp f (g ≫ h))
    P ≫ G.toTrihomData.map₂ (F.toTrihomData.omegaTgt f g h) ≅
      G.toTrihomData.omegaSrc
          (F.toTrihomData.map₁ f) (F.toTrihomData.map₁ g)
          (F.toTrihomData.map₁ h) ≫ (q₂ ≫ q₃) :=
  compOmegaMiddleBeforeGOmega F G f g h

example :
    let P' := omegaPrefixTgt F G f g h
    let q₂ := G.toTrihomData.map₂
      (F.toTrihomData.map₁ f ◁ₜ F.toTrihomData.chiApp g h)
    let q₃ := G.toTrihomData.map₂ (F.toTrihomData.chiApp f (g ≫ h))
    G.toTrihomData.omegaSrc
        (F.toTrihomData.map₁ f) (F.toTrihomData.map₁ g)
        (F.toTrihomData.map₁ h) ≫ (q₂ ≫ q₃) ≅
      P' ≫ (q₂ ≫ q₃) :=
  compOmegaMiddleGOmega F G f g h

example : compOmegaMiddle F G f g h =
    whiskerLeftIso (omegaPrefixSrc F G f g h)
        (G.map₃Iso (F.omega f g h)) ≪≫
      compOmegaMiddleAfterFOmega F G f g h :=
  compOmegaMiddle_eq_after_fomega F G f g h

example : compOmegaMiddleAfterFOmega F G f g h =
    compOmegaMiddleBeforeGOmega F G f g h ≪≫
      compOmegaMiddleGOmega F G f g h :=
  compOmegaMiddleAfterFOmega_eq_before_gomega F G f g h

#print axioms CategoryTheory.Tricategory.TrihomCells.compOmegaMiddle_eq_after_fomega
#print axioms CategoryTheory.Tricategory.TrihomCells.compOmegaMiddleAfterFOmega_eq_before_gomega

/-! ## Collapse: middle pasting to the composite target -/

example : omegaPrefixTgt F G f g h ≫
      (G.toTrihomData.map₂
        ((F.toTrihomData.map₁ f) ◁ₜ F.toTrihomData.chiApp g h) ≫
        G.toTrihomData.map₂ (F.toTrihomData.chiApp f (g ≫ h))) ≅
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h :=
  compOmegaCollapse F G f g h

/-! ## Assembly: composite source to composite target -/

example : (TrihomData.comp F.toTrihomData G.toTrihomData).omegaSrc f g h ≅
    (TrihomData.comp F.toTrihomData G.toTrihomData).omegaTgt f g h :=
  compOmega F G f g h

/-! ## Naturality -/

section Naturality

variable {f₀ f₁ : a ⟶ b} {g₀ g₁ : b ⟶ c} {h₀ h₁ : c ⟶ d}
variable (u₁ : f₀ ⟶ f₁) (u₂ : g₀ ⟶ g₁) (u₃ : h₀ ⟶ h₁)

example :
    let K := TrihomData.comp F.toTrihomData G.toTrihomData
    (((K.map₂ u₁ ⊗ₜ K.map₂ u₂) ⊗ₜ K.map₂ u₃) ◁
        (compOmega F G f₁ g₁ h₁).hom) ≫ K.omegaTgtNat u₁ u₂ u₃ =
      K.omegaSrcNat u₁ u₂ u₃ ≫
        (compOmega F G f₀ g₀ h₀).hom ▷ K.map₂ (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) :=
  compOmega_naturality F G u₁ u₂ u₃

end Naturality

#print axioms CategoryTheory.Tricategory.TrihomCells.compOmega_naturality

end CategoryTheory.Tricategory.TrihomCells.CompOmegaTests
