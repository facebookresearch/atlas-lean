/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.Ring.InfinitesimalTupleFilteredColimit
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum

/-!
The two inputs are at incomparable stages of a filtered cospan. Its two nonidentity
maps transport the inputs to the same square-zero tuple at the strictly larger join.
-/

noncomputable section

open CategoryTheory Limits

namespace MathlibExtTest.Algebra.Category.Ring.InfinitesimalTupleIncomparableRefinement

private abbrev D := DualNumber ℤ
private abbrev ring := CommRingCat.of D

private def scale (n : ℤ) : ring ⟶ ring :=
  CommRingCat.ofHom (TrivSqZeroExt.map (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))).toRingHom

private abbrev diagram : WalkingCospan ⥤ CommRingCat := cospan (scale 2) (scale 3)

private def joinLeg : ∀ j : WalkingCospan, j ⟶ WalkingCospan.one
  | none => 𝟙 _
  | some side => WidePullbackShape.Hom.term side

private def joinTerminal : IsTerminal WalkingCospan.one :=
  IsTerminal.ofUniqueHom joinLeg (fun _ _ ↦ Subsingleton.elim _ _)

private local instance : IsFiltered WalkingCospan := IsFiltered.of_isTerminal _ joinTerminal

private abbrev cocone := coconeOfDiagramTerminal joinTerminal diagram
private abbrev isColimit := colimitOfDiagramTerminal joinTerminal diagram

private theorem noLeftToRight : ¬ Nonempty (WalkingCospan.left ⟶ WalkingCospan.right) := by
  rintro ⟨f⟩
  cases f

private theorem noRightToLeft : ¬ Nonempty (WalkingCospan.right ⟶ WalkingCospan.left) := by
  rintro ⟨g⟩
  cases g

private def leftTuple : Fin 2 → diagram.obj WalkingCospan.left :=
  ![TrivSqZeroExt.inr 6, TrivSqZeroExt.inr (-9)]

private def rightTuple : Fin 2 → diagram.obj WalkingCospan.right :=
  ![TrivSqZeroExt.inr 4, TrivSqZeroExt.inr (-6)]

private def expected : Fin 2 → D := ![TrivSqZeroExt.inr 12, TrivSqZeroExt.inr (-18)]

private theorem scale_read (n m : ℤ) :
    scale n (TrivSqZeroExt.inr m) = (TrivSqZeroExt.inr (n * m) : D) := by
  change TrivSqZeroExt.map (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (TrivSqZeroExt.inr m) = _
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_map, TrivSqZeroExt.fst_inr]
  · simp only [TrivSqZeroExt.snd_map, TrivSqZeroExt.snd_inr, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]

private theorem left_read (i : Fin 2) :
    diagram.map WalkingCospan.Hom.inl (leftTuple i) = expected i := by
  rw [cospan_map_inl]
  fin_cases i
  · exact scale_read 2 6
  · exact scale_read 2 (-9)

private theorem right_read (i : Fin 2) :
    diagram.map WalkingCospan.Hom.inr (rightTuple i) = expected i := by
  rw [cospan_map_inr]
  fin_cases i
  · exact scale_read 3 4
  · exact scale_read 3 (-6)

/-- The native refinement must reach the join. Each returned map retains both nonzero
coefficients, and the transported mixed word is zero there. -/
example : ∃ (f : WalkingCospan.left ⟶ WalkingCospan.one)
    (g : WalkingCospan.right ⟶ WalkingCospan.one),
    ((diagram.map f (leftTuple 0) : D).snd, (diagram.map f (leftTuple 1) : D).snd) = (12, -18) ∧
    ((diagram.map g (rightTuple 0) : D).snd, (diagram.map g (rightTuple 1) : D).snd) = (12, -18) ∧
    diagram.map f (leftTuple 0) * diagram.map g (rightTuple 1) = 0 := by
  have equalImages (i : Fin 2) : cocone.ι.app WalkingCospan.left (leftTuple i) =
      cocone.ι.app WalkingCospan.right (rightTuple i) := by
    change diagram.map (joinTerminal.from WalkingCospan.left) (leftTuple i) =
      diagram.map (joinTerminal.from WalkingCospan.right) (rightTuple i)
    rw [Subsingleton.elim (joinTerminal.from WalkingCospan.left) WalkingCospan.Hom.inl,
      Subsingleton.elim (joinTerminal.from WalkingCospan.right) WalkingCospan.Hom.inr]
    exact (left_read i).trans (right_read i).symm
  obtain ⟨j, f, g, _⟩ :=
    (CommRingCat.FilteredColimit.stage_tuple_eq_iff_exists_refinement isColimit
      leftTuple rightTuple).mp equalImages
  have hj : j = WalkingCospan.one := by
    cases j with
    | none => rfl
    | some side =>
      cases side
      · exact (noRightToLeft ⟨g⟩).elim
      · exact (noLeftToRight ⟨f⟩).elim
  subst j
  have hf (i : Fin 2) : diagram.map f (leftTuple i) = expected i := by
    rw [Subsingleton.elim f WalkingCospan.Hom.inl]
    exact left_read i
  have hg (i : Fin 2) : diagram.map g (rightTuple i) = expected i := by
    rw [Subsingleton.elim g WalkingCospan.Hom.inr]
    exact right_read i
  refine ⟨f, g, ?_, ?_, ?_⟩
  · exact congrArg₂ (fun x y : D ↦ (x.snd, y.snd)) (hf 0) (hf 1)
  · exact congrArg₂ (fun x y : D ↦ (x.snd, y.snd)) (hg 0) (hg 1)
  · exact (congrArg₂ (· * ·) (hf 0) (hg 1)).trans (TrivSqZeroExt.inr_mul_inr ℤ 12 (-18))

end MathlibExtTest.Algebra.Category.Ring.InfinitesimalTupleIncomparableRefinement
