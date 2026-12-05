/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexContainment

/-!
# Occurrences of the original closed prefix

The closed prefix has the occurrence indices of the given history whose birth
stages are strictly before the cutoff. Its cell map uses the actual transition
from the original successor stage into the cutoff, not a map to the final
endpoint.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace HomotopicalAlgebra.OriginalClosedPrefixOccurrences

open EffectiveCellularSubcomplexExtension

universe w u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f) (cut : O)

/-- Read the original stage and attachment index from the named prefix occurrence. -/
def toAmbient (a : (prefixComplex d c cut).Cells) : {b : c.Cells // b.j < cut} :=
  ⟨⟨a.j.1, prefixNotMax a.j a.hj, a.k⟩, prefixStage_lt_endpoint a.j a.hj⟩

/-- Lift the same original attachment index at a stage strictly before the cutoff. -/
def ofAmbient (b : {b : c.Cells // b.j < cut}) : (prefixComplex d c cut).Cells := by
  let j : Set.Iic cut := ⟨b.1.j, b.2.le⟩
  have hj : ¬ IsMax j := not_isMax_iff.mpr ⟨⟨cut, le_rfl⟩, b.2⟩
  exact ⟨j, hj, b.1.k⟩

/-- The entire original attachment index is unchanged in both round-trips. -/
def occurrenceEquiv : (prefixComplex d c cut).Cells ≃ {b : c.Cells // b.j < cut} where
  toFun := toAmbient d c cut
  invFun := ofAmbient d c cut
  left_inv a := by
    obtain ⟨⟨_, _⟩, _, _⟩ := a
    rfl
  right_inv b := by
    obtain ⟨⟨_, _, _⟩, _⟩ := b
    rfl

/-- Reading an occurrence in the original history retains its generating label. -/
theorem label (a : (prefixComplex d c cut).Cells) :
    ((occurrenceEquiv d c cut a).1).i = a.i := rfl

/-- The original cell reaches the cutoff through its original successor transition. -/
theorem cellAtCut (a : (prefixComplex d c cut).Cells) :
    a.ι = (c.attachCells a.j.1 (prefixNotMax a.j a.hj)).cell a.k ≫
      c.F.map (homOfLE (Order.succ_le_of_lt (occurrenceEquiv d c cut a).2)) :=
  prefixComplex_cell_inclusion d c cut a.j a.hj a.k

/-- Postcomposition by the cutoff leg recovers the whole original cell map. -/
theorem cellAtEndpoint (a : (prefixComplex d c cut).Cells) :
    a.ι ≫ c.incl.app cut = ((occurrenceEquiv d c cut a).1).ι := by
  let stage := a.j.1
  let transition : Order.succ stage ⟶ cut :=
    homOfLE (Order.succ_le_of_lt (occurrenceEquiv d c cut a).2)
  let attached := (c.attachCells stage (prefixNotMax a.j a.hj)).cell a.k
  have h := Category.assoc attached (c.F.map transition) (c.incl.app cut)
  have natural := c.incl.naturality transition
  change c.F.map transition ≫ c.incl.app cut = c.incl.app (Order.succ stage) ≫ 𝟙 Y at natural
  have leg := natural.trans (Category.comp_id _)
  exact (congrArg (fun m => m ≫ c.incl.app cut) (cellAtCut d c cut a)).trans
    (h.trans (congrArg (fun m => attached ≫ m) leg))

end HomotopicalAlgebra.OriginalClosedPrefixOccurrences
