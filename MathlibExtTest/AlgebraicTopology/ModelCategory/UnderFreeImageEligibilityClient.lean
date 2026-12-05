/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.UnderFreeImageEligibility
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! The stock field on a supplied free-generator history, and a noninitial root test. -/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty Opposite
open HomotopicalAlgebra.UnderFreeImageCellComplex

namespace HomotopicalAlgebra.UnderFreeImageEligibility.Client

variable {C : Type u} [Category.{v} C] [ModelCategory C] [HasBinaryCoproducts C] {D : C}
  {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  [Fact μ.IsRegular] [OrderBot μ.ord.ToType]
  [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)]
  [HasIterationOfShape μ.ord.ToType (Under D)]
  {d : CofibrantGenerationData C κ}

/-- The stock eligibility consumer applies to the original labelled free generator and history. -/
theorem originalGeneratorHom (h : CellularSource d)
    (γ : d.I.toSet → Cardinal.{w}) (hc : ∀ a, IsCellularCompactAt.{w} d.I a.1.left (γ a))
    (hμ : ∀ a, γ a < μ) (a : d.I.toSet) {U V : Under D} (f : U ⟶ V)
    (c : RelativeCellComplex.{w} (fun _ : μ.ord.ToType => (freeFamily D d.I).homFamily) f) :
    PreservesColimit c.F (coyoneda.obj (op ((Under.costar D).obj a.1.left))) := by
  let : (freeFamily D d.I).IsCardinalForSmallObjectArgument μ := eligibleAt_freeFamily h γ hc hμ
  exact SmallObject.preservesColimit (freeFamily D d.I) μ ((Under.costar D).map a.1.hom)
    (ofHoms.mk a) f c

section BaseEndpoint

variable {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {U V : Under D} {f : U ⟶ V}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f.right)

omit [HasPushouts (Under D)] [HasCoproducts.{w} (Under D)] in
/-- On the actual lifted base history, compactness gives a selected endpoint, not a named stage. -/
theorem originalGeneratorEndpoint (a : d.I.toSet) {γ : Cardinal.{w}}
    (hc : IsCellularCompactAt.{w} d.I a.1.left γ) (g : (Under.costar D).obj a.1.left ⟶ V) :
    ∃ s : CellularSubcomplex c, Cardinal.mk (selected s).complex.Cells ≤ γ ∧
      ∃ b : a.1.left ⟶ s.endpoint, b ≫ s.inclusion = baseMate g ∧
        endpointFactor s b ≫ (selected s).inclusion = g := capture_on_imageHistory (c := c) hc g

end BaseEndpoint

section Noninitial

/-- A particular genuinely noninitial object under the point, rooted at the false Boolean. -/
abbrev pointedBool : Under (PUnit : Type) :=
  Under.mk (↾(fun _ : PUnit => false))

/-- The identity and the constant false endomorphism agree on the root but not on true. -/
theorem pointedBool_noninitial : ¬ Nonempty (IsInitial pointedBool) := by
  rintro ⟨hi⟩
  let collapse : pointedBool ⟶ pointedBool := Under.homMk (↾(fun _ : Bool => false)) rfl
  have he := hi.hom_ext (𝟙 pointedBool) collapse
  have hv := congrArg (fun m : pointedBool ⟶ pointedBool => m.right true) he
  change true = false at hv
  cases hv

/-- The ambient endpoint has its own distinct named root map. -/
abbrev pointedOption : Under (PUnit : Type) :=
  Under.mk (↾(fun _ : PUnit => (none : Option Bool)))

/-- The actual stage-to-target map sends false to the new root and true to its given image. -/
abbrev boolLeg : pointedBool ⟶ pointedOption :=
  Under.homMk (↾(fun x : Bool => if x then some true else none)) rfl

/-- The same free input sees the original noninitial stage and both actual summand readbacks. -/
theorem noninitialRootStage :
    let b : (PUnit : Type) ⟶ Bool := ↾(fun _ => true)
    let g := counitFactor (Z := pointedOption) (↾(fun _ : PUnit => some true))
    let k := counitFactor (Z := pointedBool) b
    coprod.inl ≫ k.right = pointedBool.hom ∧ coprod.inr ≫ k.right = b ∧ k ≫ boolLeg = g := by
  dsimp only
  let b : (PUnit : Type) ⟶ Bool := ↾(fun _ => true)
  let p : (PUnit : Type) ⟶ pointedOption.right := ↾(fun _ => some true)
  exact ⟨counitFactor_inl (Z := pointedBool) b, counitFactor_inr (Z := pointedBool) b,
    counitFactor_fac (Z := pointedBool) (W := pointedOption) b boolLeg (counitFactor p)
      ((show b ≫ boolLeg.right = p from rfl).trans
        ((baseMate_inr (counitFactor (Z := pointedOption) p)).trans
          (counitFactor_inr (Z := pointedOption) p)).symm)⟩

end Noninitial

end HomotopicalAlgebra.UnderFreeImageEligibility.Client
