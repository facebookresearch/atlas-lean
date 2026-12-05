/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageJSmallness

/-!
# The chosen rank-μ functorial factorization for literal free J images

Use the original J family at its free images and the working-rank eligibility proved from
its original domain bounds. Read the right class on the carrier using the actual adjunction;
no model structure on the under category is needed.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex
open HomotopicalAlgebra.CellularLocalizationSmallness

namespace HomotopicalAlgebra.UnderFreeImageEligibility

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C] {D : C}
  {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
  [HasIterationOfShape μ.ord.ToType (Under D)] {d : CofibrantGenerationData C κ}
  (h : CellularSource d) (hμ : commonSmallBound h < μ)

/-- Use the stock functorial small-object data for the sealed free-J eligibility at μ. -/
@[implicit_reducible]
def factorizationJ :
    FunctorialFactorizationData (freeFamily D d.J).rlp.llp (freeFamily D d.J).rlp :=
  @SmallObject.functorialFactorizationData _ _ (freeFamily D d.J) μ _ _ (eligibleAt_freeJ h μ hμ)

/-- Both chosen legs belong to the same functorial record at the original input arrow. -/
@[implicit_reducible]
def chosenJ {X Y : Under D} (f : X ⟶ Y) :
    MapFactorizationData (freeFamily D d.J).rlp.llp (freeFamily D d.J).rlp f :=
  (factorizationJ (D := D) h hμ).factorizationData f

/-- The middle map is the actual `Z.map` of that record on the original relative square. -/
@[implicit_reducible]
def chosenMapJ {X Y X' Y' : Under D} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (φ : Arrow.mk f ⟶ Arrow.mk g) : (chosenJ h hμ f).Z ⟶ (chosenJ h hμ g).Z :=
  (factorizationJ (D := D) h hμ).Z.map φ

section Readbacks

variable {X Y X' Y' : Under D} (f : X ⟶ Y) {g : X' ⟶ Y'}

/-- Read all three stock maps from the actual choice, with the same literal family and rank. -/
theorem stockMapsJ (φ : Arrow.mk f ⟶ Arrow.mk g) :
    let P := freeFamily D d.J
    let inst : P.IsCardinalForSmallObjectArgument μ := eligibleAt_freeJ h μ hμ
    (chosenJ h hμ f).i = @SmallObject.ιObj _ _ P μ _ _ inst _ _ f ∧
      (chosenJ h hμ f).p = @SmallObject.πObj _ _ P μ _ _ inst _ _ f ∧
      chosenMapJ h hμ φ = @SmallObject.objMap _ _ P μ _ _ inst _ _ φ := ⟨rfl, rfl, rfl⟩

/-- The composite and both naturality equations retain the original relative square. -/
theorem chosenNaturalityJ (φ : Arrow.mk f ⟶ Arrow.mk g) :
    let F := chosenJ h hμ f
    let G := chosenJ h hμ g
    let m := chosenMapJ h hμ φ
    F.i ≫ F.p = f ∧ F.i ≫ m = φ.left ≫ G.i ∧ m ≫ G.p = F.p ≫ φ.right := by
  let data := factorizationJ (D := D) h hμ
  exact ⟨data.fac_app, data.i_mapZ φ, data.mapZ_p φ⟩

/-- The carrier of the same chosen π lifts against the original prescribed J labels. -/
theorem chosenJ_right_originalRLP : d.J.rlp (chosenJ h hμ f).p.right :=
  let F := chosenJ h hμ f
  (free_rlp_iff d.J F.p).mp F.hp

/-- The underlying right-class witness does not replace the relative left leg or its witness. -/
theorem chosenJ_classes :
    let F := chosenJ h hμ f
    (freeFamily D d.J).rlp.llp F.i ∧ (freeFamily D d.J).rlp F.p ∧ d.J.rlp F.p.right :=
  let F := chosenJ h hμ f
  ⟨F.hi, F.hp, chosenJ_right_originalRLP h hμ f⟩

end Readbacks

end HomotopicalAlgebra.UnderFreeImageEligibility
