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

public import MathlibExt.CategoryTheory.Tricategory.Morphism.Tritransformation.Data
public import MathlibExt.CategoryTheory.Tricategory.Adjunction

/-!
# Tritransformations — cells

Gurski *An algebraic theory of tricategories*, Definition 3.3.6.

`TritransData` together with invertible modifications `Π` and `M`.
Each modification is a family of invertible 3-cells with naturality
square. The three axioms completing Definition 3.3.6 are not imposed here.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

namespace Tricategory

namespace TritransData

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
  {F G : TrihomData S T} (θ : TritransData F G)

/-- Apply precomposition by `h` to a square of 2-cells using canonical `preComp`. -/
def whiskerLeftSquare {a b c : T} (h : a ⟶ b)
    {x y z w : b ⟶ c} {p : x ⟶ y} {q : y ⟶ w} {p' : x ⟶ z} {q' : z ⟶ w}
    (s : p ≫ q ≅ p' ≫ q') :
    (h ◁ₜ p) ≫ (h ◁ₜ q) ≅ (h ◁ₜ p') ≫ (h ◁ₜ q') :=
  ((preComp h c).mapComp p q).symm ≪≫
    (preComp h c).map₂Iso s ≪≫ (preComp h c).mapComp p' q'

/-- Apply postcomposition by `h` to a square of 2-cells using canonical `postComp`. -/
def whiskerRightSquare {a b c : T} (h : b ⟶ c)
    {x y z w : a ⟶ b} {p : x ⟶ y} {q : y ⟶ w} {p' : x ⟶ z} {q' : z ⟶ w}
    (s : p ≫ q ≅ p' ≫ q') :
    (p ▷ₜ h) ≫ (q ▷ₜ h) ≅ (p' ▷ₜ h) ≫ (q' ▷ₜ h) :=
  ((postComp a h).mapComp p q).symm ≪≫
    (postComp a h).map₂Iso s ≪≫ (postComp a h).mapComp p' q'

/-- Naturality of the inverse associator using canonical `TricategoryData.assoc₂Inv`. -/
def assocInvNat {a b c d : T} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') :
    (u₁ ⊗ₜ (u₂ ⊗ₜ u₃)) ≫ assoc₂Inv f' g' h' ≅
      assoc₂Inv f g h ≫ ((u₁ ⊗ₜ u₂) ⊗ₜ u₃) :=
  (associator (a := a) (b := b) (c := c) (d := d)).inv.naturality
    (a := (f, g, h)) (b := (f', g', h')) (u₁, u₂, u₃)

variable {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}

/-- Naturality of the source pasting of `Π`. -/
def piSrcNat (u : f ⟶ f') (v : g ⟶ g') :
    ((F.map₂ u ⊗ₜ F.map₂ v) ▷ₜ θ.app c) ≫ θ.piSrc f' g' ⟶
      θ.piSrc f g ≫ (θ.app a ◁ₜ G.map₂ (u ⊗ₜ v)) :=
  𝟙 _ ⊗≫
    (whiskerRightSquare (θ.app c) (F.chiNat u v)).hom ▷ θ.thetaApp (f' ≫ g') ⊗≫
    (F.chiApp f g ▷ₜ θ.app c) ◁ (θ.thetaNat (u ⊗ₜ v)).hom ⊗≫ 𝟙 _

/-- Naturality of the target pasting of `Π`.

The six middle regions are, in order, naturality of `α`, `θ_g`, `α⁻¹`,
`θ_f`, `α`, and `χ_G`. -/
def piTgtNat (u : f ⟶ f') (v : g ⟶ g') :
    ((F.map₂ u ⊗ₜ F.map₂ v) ▷ₜ θ.app c) ≫ θ.piTgt f' g' ⟶
      θ.piTgt f g ≫ (θ.app a ◁ₜ G.map₂ (u ⊗ₜ v)) := by
  let targetWord (f : a ⟶ b) (g : b ⟶ c) :=
    α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ≫
      (F.map₁ f ◁ₜ θ.thetaApp g) ≫
      assoc₂Inv (F.map₁ f) (θ.app b) (G.map₁ g) ≫
      (θ.thetaApp f ▷ₜ G.map₁ g) ≫
      α_ₜ (θ.app a) (G.map₁ f) (G.map₁ g) ≫ (θ.app a ◁ₜ G.chiApp f g)
  change ((F.map₂ u ⊗ₜ F.map₂ v) ⊗ₜ 𝟙 (θ.app c)) ≫ targetWord f' g' ⟶
    targetWord f g ≫ (θ.app a ◁ₜ G.map₂ (u ⊗ₜ v))
  dsimp only [targetWord]
  exact 𝟙 _ ⊗≫
    (assocNat (F.map₂ u) (F.map₂ v) (𝟙 (θ.app c))).hom ▷
      ((F.map₁ f' ◁ₜ θ.thetaApp g') ≫
        assoc₂Inv (F.map₁ f') (θ.app b) (G.map₁ g') ≫
        (θ.thetaApp f' ▷ₜ G.map₁ g') ≫
        α_ₜ (θ.app a) (G.map₁ f') (G.map₁ g') ≫
        (θ.app a ◁ₜ G.chiApp f' g')) ⊗≫
    α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ◁
      ((squareTensorLeft (F.map₂ u) (θ.thetaNat v)).hom ▷
        (assoc₂Inv (F.map₁ f') (θ.app b) (G.map₁ g') ≫
          (θ.thetaApp f' ▷ₜ G.map₁ g') ≫
          α_ₜ (θ.app a) (G.map₁ f') (G.map₁ g') ≫
          (θ.app a ◁ₜ G.chiApp f' g'))) ⊗≫
    (α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ≫
        (F.map₁ f ◁ₜ θ.thetaApp g)) ◁
      ((assocInvNat (F.map₂ u) (𝟙 (θ.app b)) (G.map₂ v)).hom ▷
        ((θ.thetaApp f' ▷ₜ G.map₁ g') ≫
          α_ₜ (θ.app a) (G.map₁ f') (G.map₁ g') ≫
          (θ.app a ◁ₜ G.chiApp f' g'))) ⊗≫
    (α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ≫
        (F.map₁ f ◁ₜ θ.thetaApp g) ≫
        assoc₂Inv (F.map₁ f) (θ.app b) (G.map₁ g)) ◁
      ((squareTensorRight (θ.thetaNat u) (G.map₂ v)).hom ▷
        (α_ₜ (θ.app a) (G.map₁ f') (G.map₁ g') ≫
          (θ.app a ◁ₜ G.chiApp f' g'))) ⊗≫
    (α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ≫
        (F.map₁ f ◁ₜ θ.thetaApp g) ≫
        assoc₂Inv (F.map₁ f) (θ.app b) (G.map₁ g) ≫
        (θ.thetaApp f ▷ₜ G.map₁ g)) ◁
      ((assocNat (𝟙 (θ.app a)) (G.map₂ u) (G.map₂ v)).hom ▷
        (θ.app a ◁ₜ G.chiApp f' g')) ⊗≫
    (α_ₜ (F.map₁ f) (F.map₁ g) (θ.app c) ≫
        (F.map₁ f ◁ₜ θ.thetaApp g) ≫
        assoc₂Inv (F.map₁ f) (θ.app b) (G.map₁ g) ≫
        (θ.thetaApp f ▷ₜ G.map₁ g) ≫
        α_ₜ (θ.app a) (G.map₁ f) (G.map₁ g)) ◁
      (whiskerLeftSquare (θ.app a) (G.chiNat u v)).hom ⊗≫ 𝟙 _

/-- The canonical naturality square for a 3-cell over the terminal bicategory. -/
abbrev TerminalModificationSquare {a b : T} {p q : a ⟶ b} {m n : p ⟶ q} (Γ : m ⟶ n) : Prop :=
  (𝟙 p ◁ Γ) ≫ (λ_ n).hom = (λ_ m).hom ≫ Γ

/-- The modification equation over the terminal bicategory is automatic. -/
theorem terminalModificationSquare {a b : T} {p q : a ⟶ b} {m n : p ⟶ q} (Γ : m ⟶ n) :
    TerminalModificationSquare Γ :=
  Bicategory.leftUnitor_naturality Γ

end TritransData

/-- Gurski Definition 3.3.6, the modification data. -/
structure TritransCells (S : Type u₁) [TricategoryData.{x₁, w₁, v₁, u₁} S]
    (T : Type u₂) [TricategoryData.{x₂, w₂, v₂, u₂} T]
    (F G : TrihomData S T) extends TritransData F G where
  /-- Gurski's composition modification `Π`. -/
  pi {a b c : S} (f : a ⟶ b) (g : b ⟶ c) :
    toTritransData.piSrc f g ≅ toTritransData.piTgt f g
  /-- The modification square for `Π`. -/
  pi_naturality {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
      (u : f ⟶ f') (v : g ⟶ g') :
    ((F.map₂ u ⊗ₜ F.map₂ v) ▷ₜ
        toTritransData.app c) ◁ (pi f' g').hom ≫ toTritransData.piTgtNat u v =
      toTritransData.piSrcNat u v ≫ (pi f g).hom ▷
        (toTritransData.app a ◁ₜ G.map₂ (u ⊗ₜ v))
  /-- Gurski's unit modification `M`. -/
  m (a : S) : toTritransData.mSrc a ≅ toTritransData.mTgt a
  /-- The terminal-domain modification square for `M`. -/
  m_naturality (a : S) :
    TritransData.TerminalModificationSquare (m a).hom :=
      TritransData.terminalModificationSquare (m a).hom

end Tricategory

end CategoryTheory
