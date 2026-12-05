/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageJLeft

/-!
# Base class readbacks for the same literal free J factorization

The base trivial cofibration comes from the carrier J-cell history of the chosen left leg.
The base fibration comes from original J-RLP of the same chosen right leg. These are class
readbacks on the base category, not choices of replacements or classes on `Under D`.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.CellularLocalizationSmallness

namespace HomotopicalAlgebra.UnderFreeImageEligibility

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C] {D : C}
  {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
  [HasIterationOfShape μ.ord.ToType (Under D)] {d : CofibrantGenerationData C κ}
  (h : CellularSource d) (hμ : commonSmallBound h < μ)
  {X Y X' Y' : Under D} (f : X ⟶ Y) {g : X' ⟶ Y'}

/-- Read the two original base classes on the literal chosen legs. -/
theorem chosenJ_baseClasses :
    let F := chosenJ h hμ f
    trivialCofibrations C F.i.right ∧ fibrations C F.p.right :=
  ⟨chosenJ_left_baseTrivialCofibration h hμ f,
    d.J_rlp ▸ chosenJ_right_originalRLP h hμ f⟩

/-- Both base-class readbacks hold on the record carrying the original naturality equations. -/
theorem chosenJ_classesAndNaturality (φ : Arrow.mk f ⟶ Arrow.mk g) :
    let F := chosenJ h hμ f
    let G := chosenJ h hμ g
    let m := chosenMapJ h hμ φ
    trivialCofibrations C F.i.right ∧ fibrations C F.p.right ∧
      F.i ≫ F.p = f ∧ F.i ≫ m = φ.left ≫ G.i ∧ m ≫ G.p = F.p ≫ φ.right := by
  obtain ⟨hi, hp⟩ := chosenJ_baseClasses h hμ f
  exact ⟨hi, hp, chosenNaturalityJ h hμ f φ⟩

end HomotopicalAlgebra.UnderFreeImageEligibility
