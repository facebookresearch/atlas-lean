/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageEligibility

/-!
# The chosen functorial factorization for literal free images under a fixed object

Use the original `I`-family from the base generating data at rank `κ`. Its literal free images
under `D` use the separately supplied working rank `μ`, with no identification of the ranks.
Both legs and the middle functor come from the same small-object construction.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex

namespace HomotopicalAlgebra.UnderFreeImageEligibility

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C] {D : C}
  {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
  [HasIterationOfShape μ.ord.ToType (Under D)] {d : CofibrantGenerationData C κ}
  (h : CellularSource d) (γ : d.I.toSet → Cardinal.{w})
  (hcompact : ∀ a, IsCellularCompactAt.{w} d.I a.1.left (γ a)) (hμ : ∀ a, γ a < μ)

/-- The stock small-object factorization at `μ`, using the proved free-image eligibility. -/
@[implicit_reducible]
def factorization :
    FunctorialFactorizationData (freeFamily D d.I).rlp.llp (freeFamily D d.I).rlp :=
  @SmallObject.functorialFactorizationData _ _ (freeFamily D d.I) μ _ _
    (eligibleAt_freeFamily h γ hcompact hμ)

/-- On the original arrow, retain the actual chosen middle object and both actual chosen legs. -/
@[implicit_reducible]
def chosen {X Y : Under D} (f : X ⟶ Y) :
    MapFactorizationData (freeFamily D d.I).rlp.llp (freeFamily D d.I).rlp f :=
  (factorization (D := D) h γ hcompact hμ).factorizationData f

/-- The actual middle map on the same relative square. -/
@[implicit_reducible]
def chosenMap {X Y X' Y' : Under D} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (φ : Arrow.mk f ⟶ Arrow.mk g) :
    (chosen h γ hcompact hμ f).Z ⟶ (chosen h γ hcompact hμ g).Z :=
  (factorization (D := D) h γ hcompact hμ).Z.map φ

section ExactMaps

variable {X Y X' Y' : Under D} (f : X ⟶ Y) {g : X' ⟶ Y'}

/-- Read the two legs of the factorization and the middle map without changing any choices. -/
theorem stockMaps (φ : Arrow.mk f ⟶ Arrow.mk g) :
    let inst : (freeFamily D d.I).IsCardinalForSmallObjectArgument μ :=
      eligibleAt_freeFamily h γ hcompact hμ
    (chosen h γ hcompact hμ f).i = @SmallObject.ιObj _ _ (freeFamily D d.I) μ _ _ inst _ _ f ∧
    (chosen h γ hcompact hμ f).p = @SmallObject.πObj _ _ (freeFamily D d.I) μ _ _ inst _ _ f ∧
    chosenMap h γ hcompact hμ φ = @SmallObject.objMap _ _ (freeFamily D d.I) μ _ _ inst _ _ φ :=
  ⟨rfl, rfl, rfl⟩

/-- The original composite and both naturality squares for the same chosen factorization. -/
theorem chosenNaturality (φ : Arrow.mk f ⟶ Arrow.mk g) :
    let f₀ := chosen h γ hcompact hμ f
    let g₀ := chosen h γ hcompact hμ g
    let m := chosenMap h γ hcompact hμ φ
    f₀.i ≫ f₀.p = f ∧ f₀.i ≫ m = φ.left ≫ g₀.i ∧ m ≫ g₀.p = f₀.p ≫ φ.right := by
  let F := factorization (D := D) h γ hcompact hμ
  exact ⟨F.fac_app, F.i_mapZ φ, F.mapZ_p φ⟩

end ExactMaps

end HomotopicalAlgebra.UnderFreeImageEligibility
