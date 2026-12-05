/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalClosedPrefixSupport

set_option autoImplicit false
noncomputable section

open CategoryTheory HomotopicalAlgebra
open EffectiveCellularSubcomplexExtension OriginalClosedPrefixOccurrences
open OriginalClosedPrefixSupport

universe w u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (t : CellularSubcomplex c) (cut : O)

local notation "T" => prefixSubcomplex d c t cut

/-- The imported comparison reads the original attaching index in its full dependent fibre. -/
public theorem original_closed_prefix_original_cell (a : (prefixComplex d t.complex cut).Cells) :
    (toAmbient d c cut ((T).originalCell a)).1 =
      ({ j := a.j.1, hj := prefixNotMax a.j a.hj,
         k := t.cellIndex a.j.1 (prefixNotMax a.j a.hj) a.k } : c.Cells) :=
  originalCell_toAmbient d c t cut a

-- The reverse law lifts this very ambient witness and lands at the named prefix occurrence.
example (a : t.complex.Cells) (b b' : (prefixComplex d c cut).Cells)
    (h : t.originalCell a = (toAmbient d c cut b).1) (hne : b' ≠ b)
    (_sameLabel : b'.i = b.i) :
    let lifted := ofAmbient d t.complex cut
      ⟨a, (congrArg RelativeCellComplex.Cells.j h).symm ▸ (toAmbient d c cut b).2⟩
    (T).originalCell lifted = b ∧ (T).originalCell lifted ≠ b' := by
  have hRead := originalCell_ofAmbient d c t cut a b h
  exact ⟨hRead, fun h' => hne (h'.symm.trans hRead)⟩

-- Equal labels at the very same stage do not put an unselected index into the prefix support.
example (stage : Set.Iic cut) (hj : ¬ IsMax stage)
    (chosen : (t.complex.attachCells stage.1 (prefixNotMax stage hj)).ι)
    (other : (c.attachCells stage.1 (prefixNotMax stage hj)).ι)
    (_sameLabel : (c.attachCells stage.1 (prefixNotMax stage hj)).π other =
      (t.complex.attachCells stage.1 (prefixNotMax stage hj)).π chosen)
    (hother : other ∉ Set.range (t.cellIndex stage.1 (prefixNotMax stage hj))) :
    (T).originalCell ⟨stage, hj, chosen⟩ ∈ (T).support ∧
      (⟨stage, hj, other⟩ : (prefixComplex d c cut).Cells) ∉ (T).support := by
  refine ⟨⟨⟨stage, hj, chosen⟩, rfl⟩, ?_⟩
  intro hMem
  obtain ⟨⟨birth, hBirth, index⟩, hOccurrence⟩ :=
    (mem_support_iff d c t cut ⟨stage, hj, other⟩).mp hMem
  have hStage : birth = stage.1 := congrArg RelativeCellComplex.Cells.j hOccurrence
  subst birth
  change (⟨stage.1, hBirth, t.cellIndex stage.1 hBirth index⟩ : c.Cells) =
    ⟨stage.1, prefixNotMax stage hj, other⟩ at hOccurrence
  injection hOccurrence with _hStage hIndex
  exact hother ⟨index, hIndex⟩

-- Even a selected occurrence with the same label is excluded if not born before the cut.
example (a b : c.Cells) (_sameLabel : a.i = b.i)
    (ha : a ∈ t.support) (_hb : b ∈ t.support) (haCut : a.j < cut) (hbCut : cut ≤ b.j) :
    let projected := (fun z => (toAmbient d c cut z).1) '' (T).support
    a ∈ projected ∧ b ∉ projected := by
  dsimp only
  rw [support_image]
  exact ⟨⟨ha, haCut⟩, fun hb => (not_lt_of_ge hbCut) hb.2⟩
