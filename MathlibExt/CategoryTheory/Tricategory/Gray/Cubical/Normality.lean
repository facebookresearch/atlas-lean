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

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.OfCubical
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.EqualityIso

/-!
# Normal comparisons of the product cubical pseudofunctor

The full product construction is normal on units. Its composite comparison
is equality transport whenever the first axis arrow in the first pair,
or the second axis arrow in the second pair, is an identity, as required
by Gurski Definition 5.2.1.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : CubicalData A B C obj)

omit [Bicategory.Strict A] [Bicategory.Strict B] [Bicategory.Strict C] in
/-- The product comparison is the complete native rectangle on the given axes. -/
theorem productMapComp_eq_rectangle {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r) :
    F.productMapComp f g =
      rectangleComparison
        ((F.right p.1).map f.2) ((F.right p.1).map g.2) ((F.left r.2).map f.1)
        ((F.left q.2).map f.1) ((F.right q.1).map g.2) ((F.left r.2).map g.1)
        ((F.right p.1).map (f.2 ≫ g.2)) ((F.left r.2).map (f.1 ≫ g.1))
        (StrictFunctor.map_comp (F.right p.1) f.2 g.2)
        (StrictFunctor.map_comp (F.left r.2) f.1 g.1) (F.γ f.1 g.2) := rfl

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- An equality interchanger gives the entire product comparison as equality transport. -/
theorem productMapComp_isEqualityIso {p q r : A × B} (f : p ⟶ q) (g : q ⟶ r)
    (hγ : ∃ H : (F.right p.1).map g.2 ≫ (F.left r.2).map f.1 =
        (F.left q.2).map f.1 ≫ (F.right q.1).map g.2,
      F.γ f.1 g.2 = eqToIso H) :
    ∃ H : F.productMap (f ≫ g) = F.productMap f ≫ F.productMap g,
      F.productMapComp f g = eqToIso H := by
  obtain ⟨hγ, heq⟩ := hγ
  obtain ⟨H, hH⟩ := rectangleComparison_eqToIso
    ((F.right p.1).map f.2) ((F.right p.1).map g.2) ((F.left r.2).map f.1)
    ((F.left q.2).map f.1) ((F.right q.1).map g.2) ((F.left r.2).map g.1)
    ((F.right p.1).map (f.2 ≫ g.2)) ((F.left r.2).map (f.1 ≫ g.1))
    (StrictFunctor.map_comp (F.right p.1) f.2 g.2)
    (StrictFunctor.map_comp (F.left r.2) f.1 g.1) hγ
  refine ⟨H, ?_⟩
  rw [F.productMapComp_eq_rectangle, heq]
  exact hH

/-- The constructed pseudofunctor is normal on its complete identity one-cells. -/
theorem productPseudofunctor_map_id (hF : IsCubical F) (p : A × B) :
    (F.productPseudofunctor hF).map (𝟙 p) =
      𝟙 ((F.productPseudofunctor hF).obj p) := F.productMap_id p

/-- Its original unit Iso is precisely transport along that normality equality. -/
theorem productPseudofunctor_normal_unit (hF : IsCubical F) (p : A × B) :
    (F.productPseudofunctor hF).mapId p =
      eqToIso (F.productPseudofunctor_map_id hF p) := rfl

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The first cubical identity condition on the complete composite comparison. -/
theorem productMapComp_fst_identity {a a' : A} {b₀ b₁ b₂ : B}
    (u : b₀ ⟶ b₁) (f : a ⟶ a') (v : b₁ ⟶ b₂) (hF : IsCubical F) :
    let f₀ : (a, b₀) ⟶ (a, b₁) := (𝟙 a, u)
    let g₀ : (a, b₁) ⟶ (a', b₂) := (f, v)
    ∃ H : F.productMap (f₀ ≫ g₀) = F.productMap f₀ ≫ F.productMap g₀,
      F.productMapComp f₀ g₀ = eqToIso H := by
  dsimp only
  apply F.productMapComp_isEqualityIso
    (p := (a, b₀)) (q := (a, b₁)) (r := (a', b₂)) (𝟙 a, u) (f, v)
  refine ⟨by simp, ?_⟩
  apply Iso.ext
  exact hF.γ_id_left v

omit [Bicategory.Strict A] [Bicategory.Strict B] in
/-- The second cubical identity condition on the complete composite comparison. -/
theorem productMapComp_snd_identity {a₀ a₁ a₂ : A} {b b' : B}
    (f : a₀ ⟶ a₁) (u : b ⟶ b') (g : a₁ ⟶ a₂) (hF : IsCubical F) :
    let f₀ : (a₀, b) ⟶ (a₁, b') := (f, u)
    let g₀ : (a₁, b') ⟶ (a₂, b') := (g, 𝟙 b')
    ∃ H : F.productMap (f₀ ≫ g₀) = F.productMap f₀ ≫ F.productMap g₀,
      F.productMapComp f₀ g₀ = eqToIso H := by
  dsimp only
  apply F.productMapComp_isEqualityIso
    (p := (a₀, b)) (q := (a₁, b')) (r := (a₂, b')) (f, u) (g, 𝟙 b')
  refine ⟨by simp, ?_⟩
  apply Iso.ext
  exact hF.γ_id_right f b'

end CategoryTheory.Gray.CubicalData
