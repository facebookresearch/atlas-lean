/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Products of categorical nerves

For any small family of small categories `C i`, the nerve of their pointwise product category is
isomorphic to the product of their nerves. The forward map is induced by the evaluation functors,
and the inverse assembles a family of simplices into a functor to the product category. The
construction also applies to an empty indexing type.
-/

noncomputable section
universe u
open CategoryTheory Limits Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.NerveProducts
variable {I : Type u} (C : I → Type u) [∀ i, Category.{u} (C i)]

/-- For a small family of small categories `C i`, the simplicial set `nerve (C i)` at index `i`. -/
abbrev nerves (i : I) : SSet.{u} := nerve (C i)

/-- For a small family of small categories `C i`, the map from the nerve of their product category
to the product of their nerves induced by all evaluation functors. -/
def toProduct : nerve (∀ i, C i) ⟶ ∏ᶜ nerves C :=
  Limits.Pi.lift (fun i => nerveMap (CategoryTheory.Pi.eval C i))

/-- For each index `i`, the map `toProduct C` followed by the `i`-th simplicial product projection
equals the nerve of the categorical evaluation functor `Pi.eval C i`. -/
theorem toProduct_π (i : I) :
    toProduct C ≫ Limits.Pi.π (nerves C) i = nerveMap (CategoryTheory.Pi.eval C i) :=
  Limits.Pi.lift_comp_π _ _

/-- For a small family of small categories `C i`, the map from the product of their nerves to the
nerve of their product category, obtained by assembling the coordinate simplex functors. -/
def fromProduct : ∏ᶜ nerves C ⟶ nerve (∀ i, C i) where
  app q := ↾fun p => CategoryTheory.Functor.pi'
    (fun i => (Limits.Pi.π (nerves C) i).app q p)
  naturality q r f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact congrArg (fun F => CategoryTheory.Functor.pi' F)
      (funext (fun i => congr($((Limits.Pi.π (nerves C) i).naturality f) p)))

/-- For any small family of small categories `C i`, the nerve of the pointwise product category is
isomorphic to the product of the nerves, including when the indexing type is empty. -/
def nervePiIso : nerve (∀ i, C i) ≅ ∏ᶜ nerves C where
  hom := toProduct C
  inv := fromProduct C
  hom_inv_id := by
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    have hp : (fun i => (Limits.Pi.π (nerves C) i).app q ((toProduct C).app q p)) =
        fun i => p ⋙ CategoryTheory.Pi.eval C i :=
      funext (fun i => congr($(toProduct_π C i).app q p))
    have h := congrArg (fun F => CategoryTheory.Functor.pi' F) hp
    have he : CategoryTheory.Functor.pi' (fun i => p ⋙ CategoryTheory.Pi.eval C i) = p := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro x y f
      change p.map f = 𝟙 _ ≫ p.map f ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id]
    exact h.trans he
  inv_hom_id := by
    apply Limits.Pi.hom_ext
    intro i
    apply SSet.hom_ext
    intro q
    apply ConcreteCategory.hom_ext
    intro p
    exact congr($(toProduct_π C i).app q ((fromProduct C).app q p))

/-- For each index `i`, the forward nerve-product isomorphism followed by the `i`-th product
projection equals the nerve of `Pi.eval C i`. -/
theorem nervePiIso_π (i : I) :
    (nervePiIso C).hom ≫ Limits.Pi.π (nerves C) i = nerveMap (CategoryTheory.Pi.eval C i) :=
  toProduct_π C i

end CategoryTheory.CoherentRealization.NerveProducts
