/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalClosedPrefixOccurrences
public import MathlibExt.AlgebraicTopology.RelativeCellComplex.OriginalSubcomplexMaps

/-!
# Support of a named closed-prefix subcomplex

Restriction to the existing closed prefix pulls support back along the occurrence projection.
The comparison uses the original dependent attachment index, not its generating label.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits

namespace HomotopicalAlgebra.OriginalClosedPrefixSupport

open EffectiveCellularSubcomplexExtension OriginalClosedPrefixOccurrences

universe w u v

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (t : CellularSubcomplex c) (cut : O)

local notation "T" => prefixSubcomplex d c t cut

/-- The prefix projection commutes with the exact original-cell map. -/
theorem originalCell_toAmbient (a : (prefixComplex d t.complex cut).Cells) :
    (toAmbient d c cut ((T).originalCell a)).1 =
      t.originalCell (toAmbient d t.complex cut a).1 := by
  obtain ⟨⟨_, _⟩, _, _⟩ := a
  rfl

/-- A supplied ambient occurrence equality lifts the same selected witness into the prefix. -/
theorem originalCell_ofAmbient (a : t.complex.Cells) (b : (prefixComplex d c cut).Cells)
    (h : t.originalCell a = (toAmbient d c cut b).1) :
    (T).originalCell (ofAmbient d t.complex cut
      ⟨a, (congrArg RelativeCellComplex.Cells.j h).symm ▸ (toAmbient d c cut b).2⟩) = b := by
  let before : a.j < cut :=
    (congrArg RelativeCellComplex.Cells.j h).symm ▸ (toAmbient d c cut b).2
  let lifted := ofAmbient d t.complex cut ⟨a, before⟩
  change (T).originalCell lifted = b
  apply (occurrenceEquiv d c cut).injective
  apply Subtype.ext
  change (toAmbient d c cut ((T).originalCell lifted)).1 = (toAmbient d c cut b).1
  rw [originalCell_toAmbient]
  have hLift : (toAmbient d t.complex cut lifted).1 = a :=
    congrArg Subtype.val ((occurrenceEquiv d t.complex cut).apply_symm_apply ⟨a, before⟩)
  exact (congrArg t.originalCell hLift).trans h

/-- The selected prefix contains exactly the ambient-selected occurrences inside the cut. -/
theorem mem_support_iff (b : (prefixComplex d c cut).Cells) :
    b ∈ (T).support ↔ (toAmbient d c cut b).1 ∈ t.support := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(toAmbient d t.complex cut a).1, (originalCell_toAmbient d c t cut a).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, originalCell_ofAmbient d c t cut a b ha⟩

/-- As a set of cells of the named prefix, support is the literal preimage. -/
theorem support_preimage :
    (T).support = (fun b => (toAmbient d c cut b).1) ⁻¹' t.support := by
  ext b
  exact mem_support_iff d c t cut b

/-- Projecting the selected prefix back into the full history cuts its original support. -/
theorem support_image :
    (fun b => (toAmbient d c cut b).1) '' (T).support =
      t.support ∩ {b : c.Cells | b.j < cut} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(mem_support_iff d c t cut a).mp ha, (toAmbient d c cut a).2⟩
  · rintro ⟨hb, hcut⟩
    let a := ofAmbient d c cut ⟨b, hcut⟩
    have hRead : (toAmbient d c cut a).1 = b :=
      congrArg Subtype.val ((occurrenceEquiv d c cut).apply_symm_apply ⟨b, hcut⟩)
    exact ⟨a, (mem_support_iff d c t cut a).mpr (hRead.symm ▸ hb), hRead⟩

end HomotopicalAlgebra.OriginalClosedPrefixSupport
