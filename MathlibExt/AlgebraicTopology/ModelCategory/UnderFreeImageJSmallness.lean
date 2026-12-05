/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageRightClass
public import MathlibExt.AlgebraicTopology.ModelCategory.CellularLocalizationSmallness

/-!
# Original J-domain smallness for the literal free J family

An actual free J cellular successor has a base cofibration as its carrier. The original
I factory transports the original J-domain uniform bound to that carrier chain. Applying the
free/forgetful adjunction gives the whole source-Hom colimit of the actual relative chain.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty Opposite
open HomotopicalAlgebra.UnderFreeImageCellComplex
open HomotopicalAlgebra.CellularLocalizationSmallness

namespace HomotopicalAlgebra.UnderFreeImageEligibility

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType] {D : C}
  {d : CofibrantGenerationData C κ}

/-- The inclusion of original trivial fibrations in fibrations holds on the same carrier. -/
theorem freeI_right_le_freeJ_right (d : CofibrantGenerationData C κ) :
    (freeFamily D d.I).rlp ≤ (freeFamily D d.J).rlp := by
  rw [free_rlp_eq, free_rlp_eq, d.I_rlp, d.J_rlp]
  intro X Y p hp
  exact trivialFibrations_sub_fibrations C _ hp

/-- The left class of the literal free J family forgets to original base cofibrations. -/
theorem freeJ_left_carrier {X Y : Under D} (f : X ⟶ Y)
    (hf : (freeFamily D d.J).rlp.llp f) : cofibrations C f.right :=
  carrier_cofibration d f (antitone_llp (freeI_right_le_freeJ_right d) _ hf)

/-- This includes actual relative cellular maps, without decoding a carrier J history. -/
theorem freeJ_cellular_carrier {X Y : Under D} (f : X ⟶ Y)
    (hf : SmallObject.relativeCellMaps.{w} (freeFamily D d.J) f) : cofibrations C f.right :=
  freeJ_left_carrier f ((freeFamily D d.J).transfiniteCompositions_pushouts_coproducts_le_llp_rlp
    _ hf)

/-- The original bound of a particular J domain controls the actual relative cofibration chain. -/
theorem preserves_freeJDomain_of_carrier (h : CellularSource d) (a : d.J.toSet)
    (μ : Cardinal.{w}) [Fact μ.IsRegular] [OrderBot μ.ord.ToType] (hμ : smallBound h a < μ)
    (F : μ.ord.ToType ⥤ Under D) [F.IsWellOrderContinuous]
    (hF : ∀ j : μ.ord.ToType, ¬ IsMax j →
      cofibrations C ((F ⋙ Under.forget D).map (homOfLE (Order.le_succ j)))) :
    PreservesColimit F (coyoneda.obj (op ((Under.costar D).obj a.1.left))) := by
  let := forget_continuous F
  exact preserves_freeSourceHom F
    (CellularCofibrationTransport.preservesOriginalCofibrationChain d (h.J_domains_small a)
      μ hμ (F ⋙ Under.forget D) hF)

/-- The very same bound works for all larger regular ranks and all literal free J-cell chains. -/
theorem uniformlySmall_freeJDomain (h : CellularSource d) (a : d.J.toSet) :
    IsUniformlySmallRelativeTo.{w} (freeFamily D d.J) ((Under.costar D).obj a.1.left) := by
  refine ⟨smallBound h a, ?_⟩
  intro μ _ _ hμ F _ hF
  exact preserves_freeJDomain_of_carrier h a μ hμ F
    (fun j hj => freeJ_cellular_carrier (F.map (homOfLE (Order.le_succ j))) (hF j hj))

/-- Eligibility above the original common J bound, with the original I and J factories unchanged. -/
theorem eligibleAt_freeJ (h : CellularSource d)
    (μ : Cardinal.{w}) [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
    [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
    [HasIterationOfShape μ.ord.ToType (Under D)]
    (hμ : commonSmallBound h < μ) : (freeFamily D d.J).IsCardinalForSmallObjectArgument μ where
  isSmall := by
    let := d.J_smallObject
    let : Small.{w} d.J.toSet := (SmallObject.isSmall d.J κ).small_toSet
    change (ofHoms (fun a : d.J.toSet => (Under.costar D).map a.1.hom)).IsSmall.{w}
    infer_instance
  locallySmall := by
    let := d.J_smallObject
    let := SmallObject.locallySmall d.J κ
    exact locallySmall_of_faithful (Under.forget D)
  preservesColimit i hi _ c := by
    change ofHoms (fun a : d.J.toSet => (Under.costar D).map a.1.hom) i at hi
    cases hi with
    | mk a =>
      let : c.F.IsWellOrderContinuous := c.isWellOrderContinuous
      apply preserves_freeJDomain_of_carrier h a μ ((smallBound_le_common h a).trans_lt hμ) c.F
      intro j hj
      let P := freeFamily D d.J
      have hSteps : (P.coproducts.{w}).pushouts ≤ P.rlp.llp :=
        (pushouts_monotone P.coproducts_le_llp_rlp).trans P.rlp.llp.pushouts_le
      exact freeJ_left_carrier _ (hSteps _
        ((c.transfiniteCompositionOfShape' (I := P) (fun cell => cell.i.2)).map_mem j hj))

end HomotopicalAlgebra.UnderFreeImageEligibility
