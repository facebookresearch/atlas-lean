/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-! # A final chart change of a chosen finite Type pushout -/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.StockTransportedTypePushout

private def mark (A : Type) : Unit ⟶ Option A := ↾fun _ => none
private def leftLeg (A B : Type) : Option A ⟶ Option (A ⊕ B) := ↾Option.map Sum.inl
private def rightLeg (A B : Type) : Option B ⟶ Option (A ⊕ B) := ↾Option.map Sum.inr

private def chosen (A B : Type) : PushoutCocone (mark A) (mark B) :=
  PushoutCocone.mk (leftLeg A B) (rightLeg A B) rfl

private def desc {A B : Type} (s : PushoutCocone (mark A) (mark B)) :
    Option (A ⊕ B) ⟶ s.pt :=
  ↾fun
    | none => s.inl none
    | some (Sum.inl a) => s.inl (some a)
    | some (Sum.inr b) => s.inr (some b)

private def chosenColimit (A B : Type) : IsColimit (chosen A B) :=
  PushoutCocone.IsColimit.mk (f := mark A) (g := mark B) (W := Option (A ⊕ B))
    (inl := leftLeg A B) (inr := rightLeg A B) rfl (fun s => desc s)
    (fun _ => by ext x; cases x <;> rfl)
    (fun s => by
      ext x
      cases x with
      | none => exact congrArg (fun k : Unit ⟶ s.pt => k ()) s.condition
      | some _ => rfl)
    (fun s _ hl hr => by
      ext x
      rcases x with (_ | (a | b))
      · exact congrArg (fun k : Option A ⟶ s.pt => k none) hl
      · exact congrArg (fun k : Option A ⟶ s.pt => k (some a)) hl
      · exact congrArg (fun k : Option B ⟶ s.pt => k (some b)) hr)

private abbrev source := chosen Bool Bool
private abbrev target := chosen Bool Unit
private abbrev sourceColimit := chosenColimit Bool Bool
private abbrev targetColimit := chosenColimit Bool Unit

private def swap : Option Bool ⟶ Option Bool := ↾Option.map Bool.not
private def mergeRight : Option Bool ⟶ Option Unit := ↾Option.map (fun _ => ())

private def sourceStep : span (mark Bool) (mark Bool) ⟶ span (mark Bool) (mark Bool) :=
  spanHomMk (𝟙 (Unit : Type)) swap swap (by rfl) (by rfl)

private def targetStep : span (mark Bool) (mark Unit) ⟶ span (mark Bool) (mark Unit) :=
  spanHomMk (𝟙 (Unit : Type)) swap (𝟙 (Option Unit)) (by rfl) (by rfl)

private def across : span (mark Bool) (mark Bool) ⟶ span (mark Bool) (mark Unit) :=
  spanHomMk (𝟙 (Unit : Type)) (𝟙 (Option Bool)) mergeRight (by rfl) (by rfl)

private abbrev stepS := sourceColimit.map source sourceStep
private abbrev stepT := targetColimit.map target targetStep
private abbrev compare := sourceColimit.map target across

private theorem sourceLeft : source.inl ≫ stepS = swap ≫ source.inl :=
  sourceColimit.ι_map source sourceStep WalkingSpan.left
private theorem sourceRight : source.inr ≫ stepS = swap ≫ source.inr :=
  sourceColimit.ι_map source sourceStep WalkingSpan.right
private theorem targetLeft : target.inl ≫ stepT = swap ≫ target.inl :=
  targetColimit.ι_map target targetStep WalkingSpan.left
private theorem targetRight : target.inr ≫ stepT = 𝟙 (Option Unit) ≫ target.inr :=
  targetColimit.ι_map target targetStep WalkingSpan.right
private theorem acrossLeft : source.inl ≫ compare = 𝟙 (Option Bool) ≫ target.inl :=
  sourceColimit.ι_map target across WalkingSpan.left
private theorem acrossRight : source.inr ≫ compare = mergeRight ≫ target.inr :=
  sourceColimit.ι_map target across WalkingSpan.right

/-- The right label is moved by the source step before the comparison forgets it. -/
theorem rightBeforeComparison :
    (source.inr ≫ stepS) (some false) = some (Sum.inr true) :=
  congrArg (fun k : Option Bool ⟶ source.pt => k (some false)) sourceRight

/-- Both routes move the left input and collapse the right label to the kept point. -/
theorem twoRoutes :
    (source.inl ≫ (stepS ≫ compare)) (some false) = some (Sum.inl true) ∧
    (source.inl ≫ (compare ≫ stepT)) (some false) = some (Sum.inl true) ∧
    (source.inr ≫ (stepS ≫ compare)) (some false) = some (Sum.inr ()) ∧
    (source.inr ≫ (compare ≫ stepT)) (some false) = some (Sum.inr ()) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, sourceLeft, Category.assoc, acrossLeft]; rfl
  · rw [← Category.assoc, acrossLeft, Category.assoc, targetLeft]; rfl
  · rw [← Category.assoc, sourceRight, Category.assoc, acrossRight]; rfl
  · rw [← Category.assoc, acrossRight, Category.assoc, targetRight]; rfl

/-- The equality is one of whole maps out of the given concrete source pushout. -/
theorem wholeSquare : stepS ≫ compare = compare ≫ stepT := by
  have hl : source.inl ≫ (stepS ≫ compare) = swap ≫ target.inl := by
    rw [← Category.assoc, sourceLeft, Category.assoc, acrossLeft, Category.id_comp]
  have hl' : source.inl ≫ (compare ≫ stepT) = swap ≫ target.inl := by
    rw [← Category.assoc, acrossLeft, Category.id_comp, targetLeft]
  have hr : source.inr ≫ (stepS ≫ compare) = mergeRight ≫ target.inr := by
    rw [← Category.assoc, sourceRight, Category.assoc, acrossRight]
    ext x
    cases x <;> rfl
  have hr' : source.inr ≫ (compare ≫ stepT) = mergeRight ≫ target.inr := by
    rw [← Category.assoc, acrossRight, Category.assoc, targetRight, Category.id_comp]
  exact PushoutCocone.IsColimit.hom_ext sourceColimit (hl.trans hl'.symm) (hr.trans hr'.symm)

private abbrev TargetTip := Option (Bool ⊕ Unit)

-- On the same type, cycle the two left points and the kept right point.
private def cycle : TargetTip ≅ TargetTip where
  hom := ↾fun
    | none => none
    | some (Sum.inl false) => some (Sum.inl true)
    | some (Sum.inl true) => some (Sum.inr ())
    | some (Sum.inr _) => some (Sum.inl false)
  inv := ↾fun
    | none => none
    | some (Sum.inl false) => some (Sum.inr ())
    | some (Sum.inl true) => some (Sum.inl false)
    | some (Sum.inr _) => some (Sum.inl true)
  hom_inv_id := by
    ext x
    rcases x with (_ | (b | u))
    · rfl
    · cases b <;> rfl
    · cases u; rfl
  inv_hom_id := by
    ext x
    rcases x with (_ | (b | u))
    · rfl
    · cases b <;> rfl
    · cases u; rfl

private def finalCocone : PushoutCocone (mark Bool) (mark Unit) :=
  PushoutCocone.mk (target.inl ≫ cycle.hom) (target.inr ≫ cycle.hom) (by
    calc
      _ = (mark Bool ≫ target.inl) ≫ cycle.hom := (Category.assoc _ _ _).symm
      _ = (mark Unit ≫ target.inr) ≫ cycle.hom :=
        congrArg (fun k : Unit ⟶ TargetTip => k ≫ cycle.hom) target.condition
      _ = _ := Category.assoc _ _ _)

private def finalColimit : IsColimit finalCocone :=
  IsColimit.ofIsoColimit targetColimit
    (PushoutCocone.ext (s := target) (t := finalCocone) cycle (by rfl) (by rfl))

private abbrev compareFinal := sourceColimit.map finalCocone across
private abbrev stepFinal := targetColimit.map finalCocone targetStep

private theorem compareFinalLeft : source.inl ≫ compareFinal =
    𝟙 (Option Bool) ≫ finalCocone.inl :=
  sourceColimit.ι_map finalCocone across WalkingSpan.left
private theorem compareFinalRight : source.inr ≫ compareFinal =
    mergeRight ≫ finalCocone.inr :=
  sourceColimit.ι_map finalCocone across WalkingSpan.right
private theorem stepFinalLeft : target.inl ≫ stepFinal = swap ≫ finalCocone.inl :=
  targetColimit.ι_map finalCocone targetStep WalkingSpan.left
private theorem stepFinalRight : target.inr ≫ stepFinal =
    𝟙 (Option Unit) ≫ finalCocone.inr :=
  targetColimit.ι_map finalCocone targetStep WalkingSpan.right

/-- The two independently induced routes read the new labels on both named legs. -/
theorem transportedRoutes :
    (source.inl ≫ (stepS ≫ compareFinal)) (some false) = some (Sum.inr ()) ∧
    (source.inl ≫ (compare ≫ stepFinal)) (some false) = some (Sum.inr ()) ∧
    (source.inr ≫ (stepS ≫ compareFinal)) (some false) = some (Sum.inl false) ∧
    (source.inr ≫ (compare ≫ stepFinal)) (some false) = some (Sum.inl false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, sourceLeft, Category.assoc, compareFinalLeft]; rfl
  · rw [← Category.assoc, acrossLeft, Category.assoc, stepFinalLeft]; rfl
  · rw [← Category.assoc, sourceRight, Category.assoc, compareFinalRight]; rfl
  · rw [← Category.assoc, acrossRight, Category.assoc, stepFinalRight]; rfl

private def finalChart : target.pt ⟶ finalCocone.pt := cycle.hom

private theorem compareFinal_eq : compareFinal = compare ≫ finalChart := by
  apply PushoutCocone.IsColimit.hom_ext sourceColimit
  · calc
      _ = 𝟙 (Option Bool) ≫ finalCocone.inl := compareFinalLeft
      _ = (𝟙 (Option Bool) ≫ target.inl) ≫ finalChart := (Category.assoc _ _ _).symm
      _ = (source.inl ≫ compare) ≫ finalChart :=
        congrArg (fun k : Option Bool ⟶ target.pt => k ≫ finalChart) acrossLeft.symm
      _ = _ := Category.assoc _ _ _
  · calc
      _ = mergeRight ≫ finalCocone.inr := compareFinalRight
      _ = (mergeRight ≫ target.inr) ≫ finalChart := (Category.assoc _ _ _).symm
      _ = (source.inr ≫ compare) ≫ finalChart :=
        congrArg (fun k : Option Bool ⟶ target.pt => k ≫ finalChart) acrossRight.symm
      _ = _ := Category.assoc _ _ _

private theorem stepFinal_eq : stepFinal = stepT ≫ finalChart := by
  apply PushoutCocone.IsColimit.hom_ext targetColimit
  · calc
      _ = swap ≫ finalCocone.inl := stepFinalLeft
      _ = (swap ≫ target.inl) ≫ finalChart := (Category.assoc _ _ _).symm
      _ = (target.inl ≫ stepT) ≫ finalChart :=
        congrArg (fun k : Option Bool ⟶ target.pt => k ≫ finalChart) targetLeft.symm
      _ = _ := Category.assoc _ _ _
  · calc
      _ = 𝟙 (Option Unit) ≫ finalCocone.inr := stepFinalRight
      _ = (𝟙 (Option Unit) ≫ target.inr) ≫ finalChart := (Category.assoc _ _ _).symm
      _ = (target.inr ≫ stepT) ≫ finalChart :=
        congrArg (fun k : Option Unit ⟶ target.pt => k ≫ finalChart) targetRight.symm
      _ = _ := Category.assoc _ _ _

/-- The two whole maps still agree when both final legs are transported. -/
theorem transportedSquare : stepS ≫ compareFinal = compare ≫ stepFinal := by
  calc
    _ = stepS ≫ (compare ≫ finalChart) :=
      congrArg (fun k : source.pt ⟶ finalCocone.pt => stepS ≫ k) compareFinal_eq
    _ = (stepS ≫ compare) ≫ finalChart := (Category.assoc _ _ _).symm
    _ = (compare ≫ stepT) ≫ finalChart :=
      congrArg (fun k : source.pt ⟶ target.pt => k ≫ finalChart) wholeSquare
    _ = compare ≫ (stepT ≫ finalChart) := Category.assoc _ _ _
    _ = _ := congrArg (fun k : target.pt ⟶ finalCocone.pt => compare ≫ k) stepFinal_eq.symm

/-- Both stale routes still commute, but their expected values are the old labels. -/
theorem staleControl :
    stepS ≫ compare = compare ≫ stepT ∧
    (source.inl ≫ (stepS ≫ compare)) (some false) = some (Sum.inl true) ∧
    (source.inl ≫ (compare ≫ stepT)) (some false) = some (Sum.inl true) ∧
    (source.inr ≫ (stepS ≫ compare)) (some false) = some (Sum.inr ()) ∧
    (source.inr ≫ (compare ≫ stepT)) (some false) = some (Sum.inr ()) :=
  ⟨wholeSquare, twoRoutes⟩

/-- Leaving either route stale is detected by a named leg on the same carrier. -/
theorem oneSidedStale :
    stepS ≫ compareFinal ≠ compare ≫ stepT ∧
    stepS ≫ compare ≠ compare ≫ stepFinal := by
  constructor <;> intro h
  · have hp := congrArg (fun k : source.pt ⟶ TargetTip => k (source.inl (some false))) h
    change (source.inl ≫ (stepS ≫ compareFinal)) (some false) =
      (source.inl ≫ (compare ≫ stepT)) (some false) at hp
    rw [transportedRoutes.1, twoRoutes.2.1] at hp
    cases hp
  · have hp := congrArg (fun k : source.pt ⟶ TargetTip => k (source.inr (some false))) h
    change (source.inr ≫ (stepS ≫ compare)) (some false) =
      (source.inr ≫ (compare ≫ stepFinal)) (some false) at hp
    rw [twoRoutes.2.2.1, transportedRoutes.2.2.2] at hp
    cases hp

end MathlibExtTest.StockTransportedTypePushout
