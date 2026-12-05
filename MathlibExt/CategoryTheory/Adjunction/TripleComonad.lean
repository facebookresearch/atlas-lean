/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# The comonad of an adjoint triple

Let `t : Adjunction.Triple F G H` be an adjoint triple `F ⊣ G ⊣ H` with `F H : C ⥤ D` and
`G : D ⥤ C`. Composing its two adjunctions gives `t.adj₁.comp t.adj₂ : F ⋙ G ⊣ H ⋙ G`,
between the functor `F ⋙ G` of the monad `t.adj₁.toMonad` and the functor `H ⋙ G` of the
comonad `t.adj₂.toComonad`, both on `C`.

* `Triple.conjugateEquiv_unit_eq_counit`: under the conjugate correspondence between
  `t.adj₁.comp t.adj₂` and `Adjunction.id : 𝟭 C ⊣ 𝟭 C`, the unit `𝟭 C ⟶ F ⋙ G` of `F ⊣ G`
  corresponds to the counit `H ⋙ G ⟶ 𝟭 C` of `G ⊣ H`.
* `Triple.preservesLimitsOfSize_comonad`, `Triple.hasLimitsOfShape_coalgebra`: the comonad
  functor `H ⋙ G` preserves all limits, being a right adjoint, so the category of
  Eilenberg–Moore coalgebras of `t.adj₂.toComonad` has every limit shape that `C` has.
* `Triple.isEquivalence_comonadComparison`: if `C` and `D` have the same morphism universe,
  `G` reflects isomorphisms and `D` has equalizers of `G`-cosplit pairs, then the comparison
  functor `Comonad.comparison t.adj₂ : D ⥤ t.adj₂.toComonad.Coalgebra` is an equivalence.
-/

@[expose] public section

namespace CategoryTheory.Adjunction.Triple

open Limits

universe w w' v₁ v₂ v u₁ u₂

section

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D} (t : Triple F G H)

/-- For an adjoint triple `t : F ⊣ G ⊣ H`, the conjugate of the unit
`t.adj₁.unit : 𝟭 C ⟶ F ⋙ G` with respect to the composite adjunction
`t.adj₁.comp t.adj₂ : F ⋙ G ⊣ H ⋙ G` and `Adjunction.id : 𝟭 C ⊣ 𝟭 C` is the counit
`t.adj₂.counit : H ⋙ G ⟶ 𝟭 C`. -/
theorem conjugateEquiv_unit_eq_counit :
    conjugateEquiv (t.adj₁.comp t.adj₂) Adjunction.id t.adj₁.unit = t.adj₂.counit := by
  ext X
  rw [conjugateEquiv_adjunction_id, Adjunction.comp_counit_app, ← Category.assoc]
  exact (congrArg (· ≫ t.adj₂.counit.app X)
    (t.adj₁.right_triangle_components (H.obj X))).trans (Category.id_comp _)

/-- For an adjoint triple `t : F ⊣ G ⊣ H`, the functor `H ⋙ G` of the comonad
`t.adj₂.toComonad` preserves limits of every size. -/
theorem preservesLimitsOfSize_comonad :
    PreservesLimitsOfSize.{w', w} (t.adj₂.toComonad : C ⥤ C) :=
  (t.adj₁.comp t.adj₂).rightAdjoint_preservesLimits

/-- For an adjoint triple `t : F ⊣ G ⊣ H` and a shape `J : Type w` with `Category.{w'} J`, if
`C` has limits of shape `J` then so does the category `t.adj₂.toComonad.Coalgebra` of
Eilenberg–Moore coalgebras of the comonad `H ⋙ G`. -/
theorem hasLimitsOfShape_coalgebra (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C] :
    HasLimitsOfShape J t.adj₂.toComonad.Coalgebra := by
  have : PreservesLimitsOfSize.{w', w} (t.adj₂.toComonad : C ⥤ C) :=
    t.preservesLimitsOfSize_comonad
  exact hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (Comonad.forget _)

end

/-- For an adjoint triple `t : F ⊣ G ⊣ H` between categories `C` and `D` with the same morphism
universe `v`, if `G : D ⥤ C` reflects isomorphisms and `D` has equalizers of `G`-cosplit pairs
(`Comonad.HasEqualizerOfIsCosplitPair G`), then `Comonad.comparison t.adj₂ : D ⥤
t.adj₂.toComonad.Coalgebra` is an equivalence. -/
theorem isEquivalence_comonadComparison {C : Type u₁} {D : Type u₂} [Category.{v} C]
    [Category.{v} D] {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D} (t : Triple F G H)
    [G.ReflectsIsomorphisms] [Comonad.HasEqualizerOfIsCosplitPair G] :
    (Comonad.comparison t.adj₂).IsEquivalence := by
  have : PreservesLimitsOfSize.{0, 0} G := t.adj₁.rightAdjoint_preservesLimits
  have : Comonad.PreservesLimitOfIsCosplitPair G := ⟨fun _ _ _ => inferInstance⟩
  exact (Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms t.adj₂).eqv

end CategoryTheory.Adjunction.Triple
