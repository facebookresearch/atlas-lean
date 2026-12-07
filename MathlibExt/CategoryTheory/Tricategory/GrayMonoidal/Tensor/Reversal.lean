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

public import MathlibExt.CategoryTheory.Tricategory.GrayMonoidal.Cub3

/-!
# Reversal of the complete ternary cubical source

The three source axes are reversed and all three original interchangers
are inverted. Pairwise laws use the generic cubical variable swap; the
full ternary hexagon follows by inversion of the source equation. Target universe triples
remain independent of the source triple.
-/

@[expose] public section

namespace CategoryTheory.GrayMonoidal

open Bicategory CategoryTheory.Gray

universe x w v xD wD vD xE wE vE

/-- **Inverses of equal maps are equal**, in the only form available here: `p` is a right inverse of
`u`, `q` is a left inverse of `v`, and `u = v`.  This is how an equation between two composites of
invertible 2-cells is turned into the equation between the two reversed composites of the inverses —
the reversal is not stated, it is *found* by the cancellation in `hp` and `hq`. -/
private lemma eq_of_comp_eq_id {C : Type*} [Category C] {X Y : C} {p q : Y ⟶ X} {u v : X ⟶ Y}
    (h : u = v) (hp : p ≫ u = 𝟙 Y) (hq : v ≫ q = 𝟙 X) : p = q := by
  subst h
  calc p = p ≫ u ≫ q := by rw [hq, Category.comp_id]
    _ = (p ≫ u) ≫ q := (Category.assoc _ _ _).symm
    _ = q := by rw [hp, Category.id_comp]

namespace Cub₃

variable {A B C : Gray.{x, w, v}} {D : Gray.{xD, wD, vD}} {E : Gray.{xE, wE, vE}}

/-- Reverse the three source axes and invert all original pairwise interchangers. -/
def reverse (F : Cub₃ A B C D) : Cub₃ C B A D where
  obj c b a := F.obj a b c
  cubical :=
    { m₁ := fun x₂ x₃ => F.cubical.m₃ x₃ x₂
      m₂ := fun x₁ x₃ => F.cubical.m₂ x₃ x₁
      m₃ := fun x₁ x₂ => F.cubical.m₁ x₂ x₁
      γ₁₂ := fun x₃ {_ _} f {_ _} g => (F.cubical.γ₂₃ x₃ g f).symm
      γ₁₃ := fun x₂ {_ _} f {_ _} h => (F.cubical.γ₁₃ x₂ h f).symm
      γ₂₃ := fun x₁ {_ _} g {_ _} h => (F.cubical.γ₁₂ x₁ h g).symm
      isCubical₁₂ := fun x₃ => (F.cubical.isCubical₂₃ x₃).swap
      isCubical₁₃ := fun x₂ => (F.cubical.isCubical₁₃ x₂).swap
      isCubical₂₃ := fun x₁ => (F.cubical.isCubical₁₂ x₁).swap
      hexagon := by
        intro c c' h b b' g a a' f
        refine eq_of_comp_eq_id (F.cubical.hexagon f g h) ?_ ?_
        · simp
        · simp }

@[simp] theorem reverse_obj (F : Cub₃ A B C D) (c : C) (b : B) (a : A) :
    F.reverse.obj c b a = F.obj a b c := rfl

/-- **Reversal is an involution.**  `Iso.symm_symm` is definitional (structure eta), the `IsCubical`
fields are `Prop`s, and the index bookkeeping is its own inverse. -/
theorem reverse_reverse (F : Cub₃ A B C D) : F.reverse.reverse = F := rfl
theorem reverse_postcomp (F : Cub₃ A B C D) (G : Gray.Hom D E) :
    (F.postcomp G).reverse = F.reverse.postcomp G := by
  refine Cub₃.ext rfl (heq_of_eq (cubicalFunctor₃_ext (cubicalData₃_ext rfl rfl rfl
    (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_))))
  · funext x₃ a a' f b b' g
    ext
    dsimp only [postcomp, reverse, Gray.comp_functor, CategoryTheory.Gray.StrictFunctor.comp]
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
      StrictFunctor.map₂Iso_inv, StrictFunctor.map₂Iso_hom, Category.assoc]
    rfl
  · funext x₂ a a' f c c' h
    ext
    dsimp only [postcomp, reverse, Gray.comp_functor, CategoryTheory.Gray.StrictFunctor.comp]
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
      StrictFunctor.map₂Iso_inv, StrictFunctor.map₂Iso_hom, Category.assoc]
    rfl
  · funext x₁ b b' g c c' h
    ext
    dsimp only [postcomp, reverse, Gray.comp_functor, CategoryTheory.Gray.StrictFunctor.comp]
    simp only [Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
      StrictFunctor.map₂Iso_inv, StrictFunctor.map₂Iso_hom, Category.assoc]
    rfl

/-- The full reversal correspondence retains the original ternary values in both directions. -/
noncomputable def reverseEquiv : Cub₃ A B C D ≃ Cub₃ C B A D where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse

end Cub₃

end CategoryTheory.GrayMonoidal
