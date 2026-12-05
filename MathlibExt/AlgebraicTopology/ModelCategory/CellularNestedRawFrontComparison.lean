/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex

module

public import MathlibExt.AlgebraicTopology.ModelCategory.CellularNestedAbsoluteRawSupport
public import MathlibExt.AlgebraicTopology.ModelCategory.RawCellularSubcomplexFrontComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Comparing nested original raw fronts

Complete the same seed in two actual original I histories. Their front
comparison is the cobase change of the original raw inclusion. Its
complete cell map records exactly the selected original occurrences
outside the seed, including their original generating labels.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe w v u

open CategoryTheory Limits MorphismProperty
open CategoryTheory.SmallObject

namespace HomotopicalAlgebra.CellularNestedRawFrontComparison

open CellularNestedAbsoluteRawSupport EffectiveCellularSubcomplexContainment
open RawCellularSubcomplexFrontComplex

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ) (hCell : CellularSource d)
  {O : Type w} [LinearOrder O] [OrderBot O] [SuccOrder O] [WellFoundedLT O]
  {X Y : C} {f : X ⟶ Y}
  (c : RelativeCellComplex.{w} (fun _ : O => d.I.homFamily) f)
  (s t : CellularSubcomplex c) (hst : SupportLE d c s t)
  {D : C} (k : s.endpoint ⟶ D)

abbrev T := nested d hCell c s t hst

abbrev a : s.endpoint ⟶ t.endpoint := (T d hCell c s t hst).inclusion
abbrev smallPoint := pushout (a d hCell c s t hst) k
abbrev largePoint := pushout s.inclusion k

theorem a_inclusion : a d hCell c s t hst ≫ t.inclusion = s.inclusion :=
  containmentMap_ambient d c s t hCell.effectiveCofibrations hst

theorem descCondition :
    a d hCell c s t hst ≫ (t.inclusion ≫ pushout.inl s.inclusion k) =
      k ≫ pushout.inr s.inclusion k :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z => z ≫ pushout.inl s.inclusion k) (a_inclusion d hCell c s t hst)).trans
      pushout.condition)

/-- The comparison of the two literal completions preserves both raw
summands and uses the same completion of the original seed. -/
def comparison : smallPoint d hCell c s t hst k ⟶ largePoint d c s k :=
  pushout.desc (t.inclusion ≫ pushout.inl s.inclusion k) (pushout.inr s.inclusion k)
    (descCondition d hCell c s t hst k)

theorem comparison_inl :
    pushout.inl (a d hCell c s t hst) k ≫ comparison d hCell c s t hst k =
      t.inclusion ≫ pushout.inl s.inclusion k :=
  pushout.inl_desc _ _ _

theorem comparison_inr :
    pushout.inr (a d hCell c s t hst) k ≫ comparison d hCell c s t hst k =
      pushout.inr s.inclusion k :=
  pushout.inr_desc _ _ _

/-- The comparison cobase-changes the actual original raw I inclusion. -/
theorem comparison_isPushout :
    IsPushout (pushout.inl (a d hCell c s t hst) k) t.inclusion
      (comparison d hCell c s t hst k) (pushout.inl s.inclusion k) := by
  have hTop := IsPushout.of_hasPushout (a d hCell c s t hst) k
  have hFull : IsPushout k (a d hCell c s t hst ≫ t.inclusion)
      (pushout.inr (a d hCell c s t hst) k ≫ comparison d hCell c s t hst k)
      (pushout.inl s.inclusion k) := by
    rw [a_inclusion, comparison_inr]
    exact (IsPushout.of_hasPushout s.inclusion k).flip
  exact hFull.of_top (comparison_inl d hCell c s t hst k) hTop.flip

/-- The actual front comparison is monic by original effective cofibrations. -/
theorem comparison_mono : Mono (comparison d hCell c s t hst k) :=
  hCell.mono_of_cofibration (comparison d hCell c s t hst k) ((cofibrations C).of_isPushout
    (comparison_isPushout d hCell c s t hst k)
    (EffectiveCellularSubcomplexExtension.inclusionCofibration d c hCell.effectiveCofibrations t))

/-- The native raw occurrence equivalence of the same actual front. -/
def frontToRaw : (front d c s hCell.effectiveCofibrations k).Cells ≃
    {z : c.Cells // z ∉ s.support} :=
  rawComplementEquiv d c s hCell.effectiveCofibrations k

abbrev smallFront := front d t.complex (T d hCell c s t hst)
  hCell.effectiveCofibrations k
abbrev largeFront := front d c s hCell.effectiveCofibrations k

/-- The selected raw front occurrences embed in the original ambient front
by first reading the same original labels outside the original seed. -/
def cellEmbedding : (smallFront d hCell c s t hst k).Cells ↪
    (largeFront d hCell c s k).Cells :=
  ((frontToRaw d hCell t.complex (T d hCell c s t hst) k).toEmbedding.trans
    (outsideEmbedding d hCell c s t hst)).trans (rawToFront d c s hCell.effectiveCofibrations k)

/-- Its exact range is the original selected absolute support. -/
theorem cellEmbedding_range (z : (largeFront d hCell c s k).Cells) :
    z ∈ Set.range (cellEmbedding d hCell c s t hst k) ↔
      rawEmbedding d c s hCell.effectiveCofibrations k z ∈ t.support := by
  let e := frontToRaw d hCell c s k
  let e' := frontToRaw d hCell t.complex (T d hCell c s t hst) k
  let r := outsideEmbedding d hCell c s t hst
  have hmap (j : (smallFront d hCell c s t hst k).Cells) :
      e (cellEmbedding d hCell c s t hst k j) = r (e' j) :=
    e.apply_symm_apply _
  constructor
  · rintro ⟨j, rfl⟩
    exact (mem_range_iff d hCell c s t hst _).mp ⟨e' j, (hmap j).symm⟩
  · intro hz
    obtain ⟨j, hj⟩ := (mem_range_iff d hCell c s t hst (e z)).mpr hz
    refine ⟨e'.symm j, e.injective ?_⟩
    exact (hmap _).trans ((congrArg r (e'.apply_symm_apply j)).trans hj)

abbrev smallRaw (z : (smallFront d hCell c s t hst k).Cells) :=
  frontToRaw d hCell t.complex (T d hCell c s t hst) k z

abbrev largeRaw (z : (smallFront d hCell c s t hst k).Cells) :=
  outsideEmbedding d hCell c s t hst (smallRaw d hCell c s t hst k z)

theorem label₁ (z : (smallFront d hCell c s t hst k).Cells) :
    z.i = (smallRaw d hCell c s t hst k z).1.i :=
  rawLabel d t.complex (T d hCell c s t hst) hCell.effectiveCofibrations k z

theorem label₂ (z : (smallFront d hCell c s t hst k).Cells) :
    (smallRaw d hCell c s t hst k z).1.i = (largeRaw d hCell c s t hst k z).1.i :=
  t.originalCell_label _

theorem label₃ (z : (smallFront d hCell c s t hst k).Cells) :
    (cellEmbedding d hCell c s t hst k z).i = (largeRaw d hCell c s t hst k z).1.i :=
  rawToFront_label d c s hCell.effectiveCofibrations k _

/-- The actual selected-to-ambient front map retains every original I label. -/
theorem cellEmbedding_label (z : (smallFront d hCell c s t hst k).Cells) :
    z.i = (cellEmbedding d hCell c s t hst k z).i :=
  (label₁ d hCell c s t hst k z).trans
    ((label₂ d hCell c s t hst k z).trans (label₃ d hCell c s t hst k z).symm)

/-- The selected-to-ambient comparison retains the whole original cell map
and its exact original generator transport. -/
theorem cellEmbedding_cell (z : (smallFront d hCell c s t hst k).Cells) :
    z.ι ≫ comparison d hCell c s t hst k =
      eqToHom (congrArg (fun i : d.I.toSet => i.1.right)
        (cellEmbedding_label d hCell c s t hst k z)) ≫ (cellEmbedding d hCell c s t hst k z).ι := by
  let I (a : d.I.toSet) := a.1.right
  let r := smallRaw d hCell c s t hst k z
  let s' := largeRaw d hCell c s t hst k z
  let a' := cellEmbedding d hCell c s t hst k z
  let x := comparison d hCell c s t hst k
  have hL :
      z.ι = eqToHom (congrArg I (label₁ d hCell c s t hst k z)) ≫
        r.1.ι ≫ pushout.inl (a d hCell c s t hst) k :=
    rawCell d t.complex (T d hCell c s t hst) hCell.effectiveCofibrations k z
  have hR :
      a'.ι = eqToHom (congrArg I (label₃ d hCell c s t hst k z)) ≫
        s'.1.ι ≫ pushout.inl s.inclusion k :=
    rawToFront_cell d c s hCell.effectiveCofibrations k s'
  have hRaw : r.1.ι ≫ t.inclusion =
      eqToHom (congrArg I (label₂ d hCell c s t hst k z)) ≫ s'.1.ι :=
    t.originalCell_inclusion _
  change z.ι ≫ x = eqToHom (congrArg I (cellEmbedding_label d hCell c s t hst k z)) ≫ a'.ι
  calc
    z.ι ≫ x = eqToHom (congrArg I (label₁ d hCell c s t hst k z)) ≫ r.1.ι ≫
        (pushout.inl (a d hCell c s t hst) k ≫ x) :=
      (congrArg (fun q => q ≫ x) hL).trans ((Category.assoc _ _ _).trans
        (congrArg (fun q => eqToHom (congrArg I (label₁ d hCell c s t hst k z)) ≫ q)
          (Category.assoc _ _ _)))
    _ = eqToHom (congrArg I (label₁ d hCell c s t hst k z)) ≫ r.1.ι ≫
        (t.inclusion ≫ pushout.inl s.inclusion k) := by
      erw [comparison_inl]
    _ = eqToHom (congrArg I (label₁ d hCell c s t hst k z)) ≫
        (eqToHom (congrArg I (label₂ d hCell c s t hst k z)) ≫ s'.1.ι) ≫
          pushout.inl s.inclusion k := by
      erw [← hRaw]
      simp only [Category.assoc]
    _ = eqToHom (congrArg I (cellEmbedding_label d hCell c s t hst k z)) ≫ a'.ι := by
      erw [hR]
      simp only [← Category.assoc, eqToHom_trans]

end HomotopicalAlgebra.CellularNestedRawFrontComparison
