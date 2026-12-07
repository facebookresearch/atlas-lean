/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Data

/-!
# Trihomomorphism data tests

Compact compile-time suite pinning the independently useful `TrihomData`
contracts on arbitrary tricategories: the deep inherited `map₃` projection,
single `map₃Iso` / `mapComp₃` contracts, `χ` hom/inverse orientation, `ι` hom
orientation, `χ`-naturality endpoints, `χ` source/target orientation, `ω`
source/target and `γ` source boundaries, `δ` source/target boundaries with
inverse-right-unitor orientation, and the core internal-biequivalence
preservation contract.
-/

namespace CategoryTheory.Tricategory.TrihomDataTests

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.Tricategory
open TricategoryStruct TricategoryData

open scoped Pseudofunctor.StrongTrans

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
variable {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
variable (F : TrihomData S T)
variable {a b c d : S} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)

/-! ## Deep inherited projection map₃ -/

example {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (Γ : η ⟶ θ) :
    F.map₃ Γ = (F.homPf a b).map₂ Γ := rfl

/-! ## map₃Iso maps Iso through hom pseudofunctor -/

example {a b : S} {f g : a ⟶ b} {η θ : f ⟶ g} (s : η ≅ θ) :
    F.map₃Iso s = (F.homPf a b).map₂Iso s := rfl

/-! ## mapComp₃ splits threefold composite -/

example {a b : S} {x y z w : a ⟶ b} (p : x ⟶ y) (q : y ⟶ z) (r : z ⟶ w) :
    F.mapComp₃ p q r = (F.homPf a b).mapComp p (q ≫ r) ≪≫
      whiskerLeftIso (F.map₂ p) ((F.homPf a b).mapComp q r) := rfl

/-! ## chi orientation F f ≫ F g ⟶ F (f ≫ g) -/

example : F.chiApp f g =
    ((F.chi a b c).hom.app (f, g) : F.map₁ f ≫ F.map₁ g ⟶ F.map₁ (f ≫ g)) := rfl

example : (F.chiEquiv f g).inv =
    ((F.chi a b c).inv.app (f, g) : F.map₁ (f ≫ g) ⟶ F.map₁ f ≫ F.map₁ g) := rfl

/-! ## iota orientation 𝟙 (F a) ⟶ F (𝟙 a) -/

example (a : S) : F.iotaApp a = ((F.iota a).hom : 𝟙 (F.obj a) ⟶ F.map₁ (𝟙 a)) := rfl

/-! ## chi naturality endpoints -/

-- chiNatWhiskerLeft and chiNatWhiskerRight live in `Cells.lean`;
-- we do not raise `DataTests` layering to import `Cells` here.

example {a b c : S} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') (θ : g ⟶ g') :
    F.chiNat η θ =
      ((F.chi a b c).hom.naturality (a := (f, g)) (b := (f', g')) (η, θ) :
        (F.map₂ η ⊗ₜ F.map₂ θ) ≫ F.chiApp f' g' ≅ F.chiApp f g ≫ F.map₂ (η ⊗ₜ θ)) := rfl

/-! ## chiSrc chiTgt orientation -/

example {a b c : S} :
    chiSrc F.obj F.homPf a b c =
      (Pseudofunctor.prodMap (F.homPf a b) (F.homPf b c)).comp
        (TricategoryStruct.comp' (a := F.obj a) (b := F.obj b) (c := F.obj c)) := rfl

example {a b c : S} :
    chiTgt F.obj F.homPf a b c =
      (TricategoryStruct.comp' (a := a) (b := b) (c := c)).comp (F.homPf a c) := rfl

/-! ## omega source target boundaries -/

example : F.omegaSrc f g h =
    (F.chiApp f g ▷ₜ F.map₁ h) ≫ F.chiApp (f ≫ g) h ≫ F.map₂ (α_ₜ f g h) := rfl

example : F.omegaTgt f g h =
    α_ₜ (F.map₁ f) (F.map₁ g) (F.map₁ h) ≫
      (F.map₁ f ◁ₜ F.chiApp g h) ≫ F.chiApp f (g ≫ h) := rfl

/-! ## gamma source boundary -/

example {a b : S} (f : a ⟶ b) :
    F.gammaSrc f = (F.iotaApp a ▷ₜ F.map₁ f) ≫ F.chiApp (𝟙 a) f ≫ F.map₂ (lUnit₂ f) := rfl

/-! ## delta source target boundaries with inverse right unitor -/

example {a b : S} (f : a ⟶ b) :
    F.deltaSrc f = F.map₂ (rUnit₂Inv f) := rfl

example {a b : S} (f : a ⟶ b) :
    F.deltaTgt f =
      rUnit₂Inv (F.map₁ f) ≫ (F.map₁ f ◁ₜ F.iotaApp b) ≫ F.chiApp f (𝟙 b) := rfl

/-! ## Internal-biequivalence preservation -/

example {a b : S} {f : a ⟶ b} (hf : IsInternalBiequivalence f) :
    IsInternalBiequivalence (F.map₁ f) :=
  F.map_isInternalBiequivalence hf

end CategoryTheory.Tricategory.TrihomDataTests
