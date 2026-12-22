/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.SmallObject.GoodCellTree.DiagramSliceIntersection

/-!
# The actual next birth of an original compatible-slice filtration

This is the birth construction of `OriginalTransfiniteSliceFiltration`, kept at its original
rank and on the original component cell trees. The internally selected bounded receiving
slice and its actual intersection with the accumulated slice form the original successor square.
This module does not yet supply the well-ordered recursion or its limit-stage comparisons.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe w t uD vD uC vC

namespace CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration

open Limits DiagramActionCapture DiagramSliceExtensions DiagramSliceExhaustion

variable {D : Type uD} [Category.{vD} D] {C : Type uC} [Category.{vC} C]
  {alpha : Type t} {s : alpha → Arrow C} {F G : D ⥤ C} {f : F ⟶ G}
  {P : D → Type w} [∀ d, PartialOrder (P d)]
  (theta : PointwiseCellTreePresentation (s := s) f P)
  (L : ∀ d, LowerSetColimitData (theta.component d).tree.diagram)
  (chi : Cardinal.{w}) [Fact chi.IsRegular]

/-- A birth stores the actual produced bounded patch, intersection and original inclusions. -/
structure Birth (A : OriginalSlice theta L) (seed : Supports (P := P) chi) where
  /-- The selected bounded compatible original receiving slice. -/
  patch : Slice theta L chi
  /-- The selected bounded compatible original intersection slice. -/
  overlap : Slice theta L chi
  /-- The full original intersection inclusion into the accumulated slice. -/
  intoBefore : OriginalSlice.Inclusion (OriginalSlice.ofBounded chi overlap) A
  /-- The full original intersection inclusion into the selected patch. -/
  intoPatch : OriginalSlice.Inclusion (OriginalSlice.ofBounded chi overlap)
    (OriginalSlice.ofBounded chi patch)
  /-- The actual original next seed is contained in the produced patch. -/
  seed_le (d : D) : seed d ≤ patch.supports d
  /-- The intersection has exactly the original intersection support. -/
  overlap_support (d : D) : (overlap.supports d).1 = A.supports d ⊓ (patch.supports d).1

namespace Birth

variable {theta L chi} {A : OriginalSlice theta L} {seed : Supports (P := P) chi}
  (E : Birth theta L chi A seed)

/-- Both original lower-map isomorphisms identify the actual intersection objects. -/
def overlapIso (d : D) :
    ((L d).obj (E.overlap.supports d).1).right ≅
      ((L d).obj (A.supports d ⊓ (E.patch.supports d).1)).right :=
  ((L d).functor ⋙ Under.forget (F.obj d)).mapIso (eqToIso (E.overlap_support d))

/-- The forward original intersection comparison retains the original BEFORE leg. -/
theorem overlap_hom_before (d : D) :
    (E.overlapIso d).hom ≫ ((L d).map
      (inf_le_left : A.supports d ⊓ (E.patch.supports d).1 ≤ A.supports d)).right =
        ((L d).map (E.intoBefore.le d)).right := by
  exact congrArg Under.Hom.right
    ((L d).map_comp (E.overlap_support d).le inf_le_left)

/-- The inverse original intersection comparison retains the same BEFORE leg. -/
theorem overlap_inv_before (d : D) :
    (E.overlapIso d).inv ≫ ((L d).map (E.intoBefore.le d)).right =
      ((L d).map
        (inf_le_left : A.supports d ⊓ (E.patch.supports d).1 ≤ A.supports d)).right := by
  have hA : (E.overlap.supports d).1 ≤ A.supports d := E.intoBefore.le d
  exact congrArg Under.Hom.right ((L d).map_comp (E.overlap_support d).symm.le hA)

/-- The forward original intersection comparison retains the actual selected patch leg. -/
theorem overlap_hom_patch (d : D) :
    (E.overlapIso d).hom ≫ ((L d).map
      (inf_le_right : A.supports d ⊓ (E.patch.supports d).1 ≤
        (E.patch.supports d).1)).right = ((L d).map (E.intoPatch.le d)).right := by
  exact congrArg Under.Hom.right
    ((L d).map_comp (E.overlap_support d).le inf_le_right)

/-- The inverse original intersection comparison retains that same selected patch leg. -/
theorem overlap_inv_patch (d : D) :
    (E.overlapIso d).inv ≫ ((L d).map (E.intoPatch.le d)).right =
      ((L d).map
        (inf_le_right : A.supports d ⊓ (E.patch.supports d).1 ≤
          (E.patch.supports d).1)).right := by
  have hN : (E.overlap.supports d).1 ≤ (E.patch.supports d).1 := E.intoPatch.le d
  exact congrArg Under.Hom.right ((L d).map_comp (E.overlap_support d).symm.le hN)

/-- Conjugate the actual selected intersection action to the same original L(A ∩ N) points. -/
abbrev overlapAction {d e : D} (g : d ⟶ e) :=
  (E.overlapIso d).inv ≫ E.overlap.map g ≫ (E.overlapIso e).hom

/-- The complete original BEFORE naturality square follows from the actual overlap inclusion. -/
theorem overlap_before {d e : D} (g : d ⟶ e) :
    ((L d).map
      (inf_le_left : A.supports d ⊓ (E.patch.supports d).1 ≤ A.supports d)).right ≫
        A.map g = E.overlapAction g ≫ ((L e).map
          (inf_le_left : A.supports e ⊓ (E.patch.supports e).1 ≤ A.supports e)).right := by
  have hn := E.intoBefore.naturality g
  have hd : (E.overlap.supports d).1 ≤ A.supports d := E.intoBefore.le d
  have he : (E.overlap.supports e).1 ≤ A.supports e := E.intoBefore.le e
  change ((L d).map hd).right ≫ A.map g =
    E.overlap.map g ≫ ((L e).map he).right at hn
  calc
    _ = ((E.overlapIso d).inv ≫ ((L d).map hd).right) ≫
        A.map g := congrArg (fun k => k ≫ A.map g) (E.overlap_inv_before d).symm
    _ = (E.overlapIso d).inv ≫
        (((L d).map hd).right ≫ A.map g) := Category.assoc _ _ _
    _ = (E.overlapIso d).inv ≫
        (E.overlap.map g ≫ ((L e).map he).right) :=
      congrArg (fun k => (E.overlapIso d).inv ≫ k) hn
    _ = (E.overlapIso d).inv ≫ (E.overlap.map g ≫ ((E.overlapIso e).hom ≫
        ((L e).map (inf_le_left : A.supports e ⊓ (E.patch.supports e).1 ≤
          A.supports e)).right)) :=
      congrArg (fun k => (E.overlapIso d).inv ≫ (E.overlap.map g ≫ k))
        (E.overlap_hom_before e).symm
    _ = _ := by simp only [overlapAction, Category.assoc]

/-- The complete original patch naturality square follows from the actual overlap inclusion. -/
theorem overlap_patch {d e : D} (g : d ⟶ e) :
    ((L d).map
      (inf_le_right : A.supports d ⊓ (E.patch.supports d).1 ≤
        (E.patch.supports d).1)).right ≫ E.patch.map g =
      E.overlapAction g ≫ ((L e).map
        (inf_le_right : A.supports e ⊓ (E.patch.supports e).1 ≤
          (E.patch.supports e).1)).right := by
  have hn := E.intoPatch.naturality g
  have hd : (E.overlap.supports d).1 ≤ (E.patch.supports d).1 := E.intoPatch.le d
  have he : (E.overlap.supports e).1 ≤ (E.patch.supports e).1 := E.intoPatch.le e
  change ((L d).map hd).right ≫ E.patch.map g =
    E.overlap.map g ≫ ((L e).map he).right at hn
  calc
    _ = ((E.overlapIso d).inv ≫ ((L d).map hd).right) ≫
        E.patch.map g := congrArg (fun k => k ≫ E.patch.map g) (E.overlap_inv_patch d).symm
    _ = (E.overlapIso d).inv ≫
        (((L d).map hd).right ≫ E.patch.map g) := Category.assoc _ _ _
    _ = (E.overlapIso d).inv ≫
        (E.overlap.map g ≫ ((L e).map he).right) :=
      congrArg (fun k => (E.overlapIso d).inv ≫ k) hn
    _ = (E.overlapIso d).inv ≫ (E.overlap.map g ≫ ((E.overlapIso e).hom ≫
        ((L e).map (inf_le_right : A.supports e ⊓ (E.patch.supports e).1 ≤
          (E.patch.supports e).1)).right)) :=
      congrArg (fun k => (E.overlapIso d).inv ≫ (E.overlap.map g ≫ k))
        (E.overlap_hom_patch e).symm
    _ = _ := by simp only [overlapAction, Category.assoc]

/-- AFTER is the original lower-union pushout construction with the derived overlap actions. -/
def after : OriginalSlice theta L :=
  unionSlice theta L A (OriginalSlice.ofBounded chi E.patch)
    E.overlapAction E.overlap_before E.overlap_patch

/-- The actual full original BEFORE-to-AFTER inclusion. -/
def beforeInclusion : OriginalSlice.Inclusion A E.after :=
  leftUnionInclusion theta L A (OriginalSlice.ofBounded chi E.patch)
    E.overlapAction E.overlap_before E.overlap_patch

/-- The selected patch retains its full original natural inclusion into AFTER. -/
def patchInclusion : OriginalSlice.Inclusion (OriginalSlice.ofBounded chi E.patch) E.after :=
  rightUnionInclusion theta L A (OriginalSlice.ofBounded chi E.patch)
    E.overlapAction E.overlap_before E.overlap_patch

/-- Each component successor is the actual pushout on the original selected overlap object. -/
theorem componentIsPushout (d : D) :
    IsPushout (E.intoBefore.toNatTrans.app d) (E.intoPatch.toNatTrans.app d)
      (E.beforeInclusion.toNatTrans.app d) (E.patchInclusion.toNatTrans.app d) := by
  refine (unionCoefficientIsPushout theta L A
    (OriginalSlice.ofBounded chi E.patch) d).of_iso'
    (E.overlapIso d) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · change (E.overlapIso d).hom ≫ ((L d).map
      (inf_le_left : A.supports d ⊓ (E.patch.supports d).1 ≤ A.supports d)).right =
        ((L d).map (E.intoBefore.le d)).right ≫ 𝟙 _
    rw [Category.comp_id]
    exact E.overlap_hom_before d
  · change (E.overlapIso d).hom ≫ ((L d).map
      (inf_le_right : A.supports d ⊓ (E.patch.supports d).1 ≤
        (E.patch.supports d).1)).right = ((L d).map (E.intoPatch.le d)).right ≫ 𝟙 _
    rw [Category.comp_id]
    exact E.overlap_hom_patch d
  · change 𝟙 _ ≫ ((L d).map
      (le_sup_left : A.supports d ≤ A.supports d ⊔ (E.patch.supports d).1)).right =
        ((L d).map le_sup_left).right ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  · change 𝟙 _ ≫ ((L d).map
      (le_sup_right : (E.patch.supports d).1 ≤ A.supports d ⊔ (E.patch.supports d).1)).right =
        ((L d).map le_sup_right).right ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

/-- Every successor is a whole original diagram pushout with all original component functions. -/
theorem isPushout :
    IsPushout E.intoBefore.toNatTrans E.intoPatch.toNatTrans
      E.beforeInclusion.toNatTrans E.patchInclusion.toNatTrans :=
  IsPushout.of_forall_isPushout_app E.componentIsPushout

/-- Every genuinely new original label lies in the actual chosen bounded patch. -/
theorem new_mem_patch (d : D) {a : P d} (ha : a ∈ E.after.supports d)
    (hOld : a ∉ A.supports d) : a ∈ (E.patch.supports d).1 := by
  change a ∈ A.supports d ⊔ (E.patch.supports d).1 at ha
  exact ha.resolve_left hOld

/-- The literal original component difference is bounded by the actual selected patch. -/
theorem difference_bound (d : D) :
    HasCardinalLT (CellTree.Increment (A.supports d) (E.after.supports d)) chi :=
  (E.patch.supports d).2.of_injective
    (fun a => (⟨a.1, E.new_mem_patch d a.2.1 a.2.2⟩ :
      ((E.patch.supports d).1 : Set (P d))))
    (fun _ _ h => Subtype.ext (congrArg
      (fun a : ((E.patch.supports d).1 : Set (P d)) => a.1) h))

/-- The actual relative tree on the literal AFTER minus BEFORE original label set. -/
def differenceTree (d : D) :
    CellTree s ((L d).obj (A.supports d)).right
      (P := CellTree.Increment (A.supports d) (E.after.supports d)) :=
  CellTreeIncrement.tree (theta.component d).tree (L d)
    (A.supports d) (E.after.supports d) (E.beforeInclusion.le d)

/-- That original difference tree represents the same entire original successor component. -/
theorem differenceTree_hom (d : D) :
    (E.differenceTree d).hom = E.beforeInclusion.toNatTrans.app d := rfl

/-- The full new-label carrier keeps the original object and the original component label. -/
abbrev NewLabels := {p : Σ d : D, P d //
  p.2 ∈ E.after.supports p.1 ∧ p.2 ∉ A.supports p.1}

/-- The total new-label bound is derived from the actual produced patch's total bound. -/
theorem newLabels_bound : HasCardinalLT E.NewLabels chi :=
  E.patch.labels_lt.of_injective
    (fun p => (⟨p.1.1, ⟨p.1.2, E.new_mem_patch p.1.1 p.2.1 p.2.2⟩⟩ :
      Σ d : D, ((E.patch.supports d).1 : Set (P d))))
    (fun _ _ h => Subtype.ext (congrArg
      (fun p : Σ d : D, ((E.patch.supports d).1 : Set (P d)) =>
        (⟨p.1, p.2.1⟩ : Σ d : D, P d)) h))

end Birth

variable [LocallySmall.{w} C] [HasBinaryCoproducts C]
  (hUncountable : Cardinal.aleph0 < chi) (hArrow : HasCardinalLT (Arrow D) chi)
  (good : ∀ d, (theta.component d).tree.IsGood chi)

/-- Produce the actual next bounded compatible birth from the original source data. -/
def nextBirth (A : OriginalSlice theta L) (seed : Supports (P := P) chi) :
    Birth theta L chi A seed := by
  apply Classical.choice
  obtain ⟨N, Nprime, hseed, hinf, hA, hN⟩ :=
    DiagramSliceIntersection.existsGenericBoundedCompatibleIntersection
      theta L A chi hUncountable hArrow good seed
  exact ⟨{ patch := N, overlap := Nprime
           intoBefore := Classical.choice hA, intoPatch := Classical.choice hN
           seed_le := hseed, overlap_support := hinf }⟩

end CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration
