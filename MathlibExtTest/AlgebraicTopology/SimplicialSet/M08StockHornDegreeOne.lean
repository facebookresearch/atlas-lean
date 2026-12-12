/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-! # Two labelled missing edges of the inner two-horn in degree one

The pushout glues two labelled copies of the degree-one horn data to one old copy.
The missing face `δ₁` remains distinct on the two cell labels.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace M08StockHornDegreeOne

abbrev hornSub : (Δ[2] : SSet.{0}).Subcomplex := Λ[2, (1 : Fin 3)]
abbrev HornEdge : Type := (hornSub : SSet.{0}).obj (op ⦋1⦌)
abbrev TriangleEdge : Type := (Δ[2] : SSet.{0}).obj (op ⦋1⦌)

/-- The labelled degree-one component of the literal horn inclusion. -/
def domainToCell : (Bool × HornEdge) ⟶ (Bool × TriangleEdge) :=
  ↾fun pair => (pair.1, hornSub.ι.app (op ⦋1⦌) pair.2)

/-- Both copies of the horn attach to the same old copy. -/
def domainToOld : (Bool × HornEdge) ⟶ HornEdge :=
  ↾fun pair => pair.2

abbrev Joined := Types.Pushout domainToCell domainToOld

def cellEdge (label : Bool) (edge : TriangleEdge) : Joined :=
  Types.Pushout.inl domainToCell domainToOld (label, edge)

def oldEdge (edge : HornEdge) : Joined :=
  Types.Pushout.inr domainToCell domainToOld edge

def standardFace (i : Fin 3) : TriangleEdge :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i)

def includedFace (i : Fin 3) (hi : i ≠ 1) : HornEdge :=
  ⟨standardFace i, (SSet.objEquiv_symm_δ_mem_horn_iff i (1 : Fin 3)).2 hi⟩

/-- The degree-one elements represented by `δ₁` in the two cells. -/
def missingEdge (label : Bool) : Joined := cellEdge label (standardFace 1)

theorem horn_glued_on_each_label (label : Bool) (edge : HornEdge) :
    cellEdge label (hornSub.ι.app (op ⦋1⦌) edge) = oldEdge edge :=
  congrArg (fun f : (Bool × HornEdge) ⟶ Joined => f (label, edge))
    (Types.Pushout.condition domainToCell domainToOld)

theorem included_faces_share_old (i : Fin 3) (hi : i ≠ 1) :
    cellEdge false (standardFace i) = oldEdge (includedFace i hi) ∧
      cellEdge true (standardFace i) = oldEdge (includedFace i hi) :=
  ⟨horn_glued_on_each_label false (includedFace i hi),
    horn_glued_on_each_label true (includedFace i hi)⟩

private theorem domainToCell_mono : Mono domainToCell := by
  apply (CategoryTheory.mono_iff_injective domainToCell).2
  intro left right h
  change (left.1, left.2.val) = (right.1, right.2.val) at h
  exact Prod.ext (congrArg (fun pair : Bool × TriangleEdge => pair.1) h)
    (Subtype.ext (congrArg (fun pair : Bool × TriangleEdge => pair.2) h))

private theorem missing_not_in_horn : standardFace 1 ∉ hornSub.obj (op ⦋1⦌) :=
  (SSet.objEquiv_symm_δ_notMem_horn_iff (1 : Fin 3) 1).2 rfl

private theorem missing_outside_range (label : Bool) :
    (label, standardFace 1) ∉ Set.range domainToCell := by
  rintro ⟨source, h⟩
  change (source.1, source.2.val) = (label, standardFace 1) at h
  have hval : source.2.val = standardFace 1 :=
    congrArg (fun pair : Bool × TriangleEdge => pair.2) h
  have hhorn : source.2.val ∈ hornSub.obj (op ⦋1⦌) := source.2.property
  rw [hval] at hhorn
  exact missing_not_in_horn hhorn

/-- The old horn does not identify the two literal missing edges. -/
theorem missing_edges_distinct : missingEdge false ≠ missingEdge true := by
  intro h
  change (Quot.mk (Types.Pushout.Rel domainToCell domainToOld)
    (Sum.inl (false, standardFace 1)) : Joined) =
    Quot.mk _ (Sum.inl (true, standardFace 1)) at h
  have hrel := (@Types.Pushout.quot_mk_eq_iff _ _ _ domainToCell domainToOld
    domainToCell_mono (Sum.inl (false, standardFace 1)) (Sum.inl (true, standardFace 1))).1 h
  rcases (Types.Pushout.inl_rel'_inl_iff domainToCell domainToOld
    (false, standardFace 1) (true, standardFace 1)).1 hrel with same | ⟨source, _, _, hs, _⟩
  · exact (by decide : false ≠ true) (congrArg (fun pair : Bool × TriangleEdge => pair.1) same)
  · exact missing_outside_range false ⟨source, hs.symm⟩

theorem missing_edge_not_old (label : Bool) (edge : HornEdge) :
    missingEdge label ≠ oldEdge edge := by
  intro h
  obtain ⟨source, hs, _⟩ := (@Types.Pushout.inl_eq_inr_iff _ _ _ domainToCell domainToOld
    domainToCell_mono (label, standardFace 1) edge).1 h
  exact missing_outside_range label ⟨source, hs⟩

end M08StockHornDegreeOne
