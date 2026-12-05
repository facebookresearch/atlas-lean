/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageBatchCapture
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularLocalizationSmallness
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Fixed working-rank eligibility for the literal free-image family

For an arbitrary history of the free images of the original generators, the carrier chain is an
original cofibration chain. Compactness of the original generating domains controls that chain,
and the free/forgetful adjunction transports the actual source-Hom colimit under the given root.
This argument does not identify the carrier chain as an original generating-cell history.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty Opposite
open HomotopicalAlgebra.UnderFreeImageCellComplex

namespace HomotopicalAlgebra.UnderFreeImageEligibility

variable {C : Type u} [Category.{v} C] {D A : C} [HasBinaryCoproducts C]

/-- Free-source Hom is the base-source Hom on the actual underlying objects and postcomposition. -/
def freeSourceHom (A : C) : coyoneda.obj (op ((Under.costar D).obj A)) ≅
    Under.forget D ⋙ coyoneda.obj (op A) :=
  (Under.costarAdjForget D).compCoyonedaIso.app (op A)

/-- A source-Hom colimit on the forgotten chain gives the actual free-source Hom colimit. -/
theorem preserves_freeSourceHom {O : Type w} [LinearOrder O] [OrderBot O] (F : O ⥤ Under D)
    (h : PreservesColimit (F ⋙ Under.forget D) (coyoneda.obj (op A))) :
    PreservesColimit F (coyoneda.obj (op ((Under.costar D).obj A))) := by
  let : IsConnected O := IsFiltered.isConnected O
  let := h
  exact preservesColimit_of_natIso F (freeSourceHom (D := D) A).symm

omit [HasBinaryCoproducts C] in
/-- Forgetting preserves the actual strict predecessor colimits of a continuous chain. -/
theorem forget_continuous {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O]
    (F : O ⥤ Under D) [F.IsWellOrderContinuous] : (F ⋙ Under.forget D).IsWellOrderContinuous where
  nonempty_isColimit j hj := by
    have hb : (⊥ : O) < j := bot_lt_iff_ne_bot.mpr (by
      intro he
      subst j
      simp at hj)
    let : Nonempty (Set.Iio j) := ⟨⟨⊥, hb⟩⟩
    let : IsConnected (Set.Iio j) := IsFiltered.isConnected _
    exact ⟨isColimitOfPreserves (Under.forget D) (F.isColimitOfIsWellOrderContinuous j hj)⟩

section CarrierCofibrations

variable [ModelCategory C] {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)

/-- An old trivial fibration on carriers lifts against each literal free generator. -/
theorem free_rlp_of_carrier {X Y : Under D} (p : X ⟶ Y)
    (hp : trivialFibrations C p.right) : (freeFamily D d.I).rlp p := by
  intro U V i hi
  change ofHoms (fun a : d.I.toSet => (Under.costar D).map a.1.hom) i at hi
  cases hi with
  | mk a =>
    apply ((Under.costarAdjForget D).hasLiftingProperty_iff a.1.hom p).2
    exact (show d.I.rlp p.right from d.I_rlp ▸ hp) _ a.2

/-- Test a relative left map against any base trivial fibration, rooted by the given square. -/
theorem carrier_cofibration {X Y : Under D} (f : X ⟶ Y)
    (hf : (freeFamily D d.I).rlp.llp f) : cofibrations C f.right := by
  rw [← trivialFibrations_llp]
  intro S T p hp
  constructor
  intro a b sq
  let S' : Under D := Under.mk (X.hom ≫ a)
  let T' : Under D := Under.mk (Y.hom ≫ b)
  let a' : X ⟶ S' := Under.homMk a rfl
  let b' : Y ⟶ T' := Under.homMk b rfl
  let p' : S' ⟶ T' := Under.homMk p (by
    change (X.hom ≫ a) ≫ p = Y.hom ≫ b
    rw [Category.assoc, sq.w, ← Category.assoc, Under.w])
  let sq' : CommSq a' f p' b' := ⟨Under.UnderMorphism.ext sq.w⟩
  let : HasLiftingProperty f p' := hf _ (free_rlp_of_carrier d p' hp)
  let lift := sq'.lift
  refine ⟨⟨⟨lift.right, ?_, ?_⟩⟩⟩
  · exact congrArg (fun m => m.right) sq'.fac_left
  · exact congrArg (fun m => m.right) sq'.fac_right

/-- The actual successor of a free-image history forgets to an original cofibration. -/
theorem carrier_successor {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O]
    [WellFoundedLT O] {X Y : Under D} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} (fun _ : O => (freeFamily D d.I).homFamily) f)
    (j : O) (hj : ¬ IsMax j) :
    cofibrations C ((c.F ⋙ Under.forget D).map (homOfLE (Order.le_succ j))) := by
  let P := freeFamily D d.I
  have hSteps : (P.coproducts.{w}).pushouts ≤ P.rlp.llp :=
    (pushouts_monotone P.coproducts_le_llp_rlp).trans P.rlp.llp.pushouts_le
  have hj' := (c.transfiniteCompositionOfShape' (I := P) (fun cell => cell.i.2)).map_mem j hj
  exact carrier_cofibration d _ (hSteps _ hj')

end CarrierCofibrations

/-- The original compactness bounds suffice for the *literal* free images at the given rank μ. -/
theorem eligibleAt_freeFamily [ModelCategory C] {κ μ : Cardinal.{w}} [Fact κ.IsRegular]
    [OrderBot κ.ord.ToType] [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
    [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
    [HasIterationOfShape μ.ord.ToType (Under D)]
    {d : CofibrantGenerationData C κ} (h : CellularSource d)
    (γ : d.I.toSet → Cardinal.{w}) (hγ : ∀ a, IsCellularCompactAt.{w} d.I a.1.left (γ a))
    (hμ : ∀ a, γ a < μ) : (freeFamily D d.I).IsCardinalForSmallObjectArgument μ where
  isSmall := by
    let := d.I_smallObject
    let : Small.{w} d.I.toSet := (SmallObject.isSmall d.I κ).small_toSet
    change (ofHoms (fun a : d.I.toSet => (Under.costar D).map a.1.hom)).IsSmall.{w}
    infer_instance
  locallySmall := by
    let := d.I_smallObject
    let := SmallObject.locallySmall d.I κ
    exact locallySmall_of_faithful (Under.forget D)
  preservesColimit i hi _ c := by
    change ofHoms (fun a : d.I.toSet => (Under.costar D).map a.1.hom) i at hi
    cases hi with
    | mk a =>
      let : c.F.IsWellOrderContinuous := c.isWellOrderContinuous
      let := forget_continuous c.F
      apply preserves_freeSourceHom c.F
      exact CellularLocalizationSmallness.preserves_original_cofibration_chain_of_compact
        h (hγ a) μ (hμ a) (c.F ⋙ Under.forget D) (carrier_successor d c)

end HomotopicalAlgebra.UnderFreeImageEligibility
