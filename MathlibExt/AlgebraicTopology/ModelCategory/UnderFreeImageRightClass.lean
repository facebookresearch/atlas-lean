/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageFactorization

/-!
# The right class of the literal free-image factorization

The free/forgetful adjunction compares lifting against a literal free generator with lifting
against its original base label on the carrier. Apply this to the exact chosen right leg without
changing the middle object, left leg or working rank.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open HomotopicalAlgebra.UnderFreeImageCellComplex

namespace HomotopicalAlgebra.UnderFreeImageEligibility

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] {D : C}

/-- The test at a literal free arrow is the original test on the actual carrier arrow. -/
theorem free_lifting_iff {A B : C} (a : A ⟶ B) {X Y : Under D} (p : X ⟶ Y) :
    HasLiftingProperty ((Under.costar D).map a) p ↔ HasLiftingProperty a p.right :=
  (Under.costarAdjForget D).hasLiftingProperty_iff a p

/-- In the actual adjoint square the diagonal reads back as its base mate. -/
theorem free_lift_mate {A B : C} {a : A ⟶ B} {X Y : Under D} {p : X ⟶ Y}
    {x : (Under.costar D).obj A ⟶ X} {y : (Under.costar D).obj B ⟶ Y}
    (sq : CommSq x ((Under.costar D).map a) p y) (lift : sq.LiftStruct) :
    ((sq.rightAdjointLiftStructEquiv (Under.costarAdjForget D)) lift).l = baseMate lift.l := rfl

/-- Right lifting against the literal indexed image is equivalent to the original carrier test. -/
theorem free_rlp_iff (P : MorphismProperty C) {X Y : Under D} (p : X ⟶ Y) :
    (freeFamily D P).rlp p ↔ P.rlp p.right := by
  constructor
  · intro hp A B a ha
    let label : P.toSet := ⟨Arrow.mk a, ha⟩
    exact (free_lifting_iff a p).mp (hp ((Under.costar D).map a) (ofHoms.mk label))
  · intro hp A B a ha
    change ofHoms (fun label : P.toSet => (Under.costar D).map label.1.hom) a at ha
    cases ha with
    | mk label => exact (free_lifting_iff label.1.hom p).mpr (hp _ label.2)

/-- Equality of the relative right class with the inverse image of the prescribed base class. -/
theorem free_rlp_eq (P : MorphismProperty C) :
    (freeFamily D P).rlp = P.rlp.inverseImage (Under.forget D) := by
  ext X Y p
  exact free_rlp_iff P p

section Chosen

variable [ModelCategory C] {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
  [HasIterationOfShape μ.ord.ToType (Under D)] {d : CofibrantGenerationData C κ}
  (h : CellularSource d) (γ : d.I.toSet → Cardinal.{w})
  (hc : ∀ a, IsCellularCompactAt.{w} d.I a.1.left (γ a)) (hμ : ∀ a, γ a < μ)
  {X Y : Under D} (f : X ⟶ Y)

/-- The actual rank-`μ` right factor lifts against the original prescribed `I` on carriers. -/
theorem chosen_right_originalRLP : d.I.rlp (chosen h γ hc hμ f).p.right :=
  (free_rlp_iff d.I (chosen h γ hc hμ f).p).mp (chosen h γ hc hμ f).hp

/-- The same right factor is a base trivial fibration by the prescribed class equality. -/
theorem chosen_right_baseTrivialFibration :
    trivialFibrations C (chosen h γ hc hμ f).p.right :=
  d.I_rlp ▸ chosen_right_originalRLP h γ hc hμ f

/-- Read the right class while retaining the chosen left leg and composite. -/
theorem chosen_classes :
    let F := chosen h γ hc hμ f
    (freeFamily D d.I).rlp.llp F.i ∧ (freeFamily D d.I).rlp F.p ∧
      d.I.rlp F.p.right ∧ F.i ≫ F.p = f :=
  let F := chosen h γ hc hμ f
  ⟨F.hi, F.hp, chosen_right_originalRLP h γ hc hμ f, F.fac⟩

end Chosen

end HomotopicalAlgebra.UnderFreeImageEligibility
