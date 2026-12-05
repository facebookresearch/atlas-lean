/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularSource
public import MathlibExt.AlgebraicTopology.ModelCategory.EffectiveCellularSubcomplexContainment

/-!
# The original occurrences in a nested raw support

The actual original containment makes the seed a subcomplex of the selected
support. Its complement is precisely the selected absolute occurrences
outside the seed. All comparisons use the original fixed attaching labels
and their literal occurrence embeddings.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe w v u

open CategoryTheory

namespace HomotopicalAlgebra.CellularNestedAbsoluteRawSupport

open EffectiveCellularSubcomplexContainment

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)

/-- The seed with its actual original containment in the selected support. -/
abbrev nested : CellularSubcomplex t.complex := asSubcomplex d c s t hCell.effectiveCofibrations hst

/-- Reading the nested occurrence in the full original ambient history
is the literal original occurrence of the seed. -/
theorem originalCell_nested (a : s.complex.Cells) :
    t.originalCell ((nested d hCell c s t hst).originalCell a) = s.originalCell a := by
  exact congrArg
    (fun k : (c.attachCells a.j a.hj).ι =>
      ({ j := a.j, hj := a.hj, k := k } : c.Cells))
    (stageCell_original d c s t hst a.j a.hj a.k)

/-- Selection in the nested seed is exactly original absolute seed membership. -/
theorem mem_nested_iff (a : t.complex.Cells) :
    a ∈ (nested d hCell c s t hst).support ↔ t.originalCell a ∈ s.support := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (originalCell_nested d hCell c s t hst b).symm.trans
      (congrArg t.originalCell hb)⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, t.originalCell_injective ?_⟩
    exact (originalCell_nested d hCell c s t hst b).trans hb

/-- Every remaining selected raw occurrence embeds in the original absolute
raw occurrences outside the original seed, with its original membership. -/
def outsideEmbedding :
    {a : t.complex.Cells // a ∉ (nested d hCell c s t hst).support} ↪
      {a : c.Cells // a ∉ s.support} where
  toFun a := ⟨t.originalCell a.val, fun h =>
    a.property ((mem_nested_iff d hCell c s t hst a.val).mpr h)⟩
  inj' _ _ h := Subtype.ext (t.originalCell_injective (congrArg Subtype.val h))

/-- Its exact range gives the original absolute selected occurrences outside
the seed. This retains the whole family of ambient labels. -/
theorem mem_range_iff (a : {a : c.Cells // a ∉ s.support}) :
    a ∈ Set.range (outsideEmbedding d hCell c s t hst) ↔ a.val ∈ t.support := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b.val, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    let h : b ∉ (nested d hCell c s t hst).support := fun ht =>
      a.property (hb ▸ (mem_nested_iff d hCell c s t hst b).mp ht)
    exact ⟨⟨b, h⟩, Subtype.ext hb⟩

end HomotopicalAlgebra.CellularNestedAbsoluteRawSupport
