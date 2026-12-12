/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedAlgebraColimits

/-!
# Shaped points of a split algebra coequalizer

The nonidentity parallel maps on a real triple both swap its first two entries. One also
replaces its third entry; the coequalizer drops that entry. The actual two components of
a shaped point distinguish the swapped readback from the unswapped one.
-/

noncomputable section

open CategoryTheory Limits Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev Pair := CommAlgCat.of ℝ (ℝ × ℝ)
private abbrev Chart := CommAlgCat.of ℝ ((ℝ × ℝ) × ℝ)
private abbrev Stage := CommAlgCat.of ℝ (ℝ × DualNumber ℝ)

private def drop : Chart ⟶ Pair := ofHom (AlgHom.fst ℝ (ℝ × ℝ) ℝ)

private def sectionMap : Pair ⟶ Chart := ofHom
  ((AlgHom.id ℝ (ℝ × ℝ)).prod (AlgHom.fst ℝ ℝ ℝ))

private def swap : Chart ⟶ Chart := ofHom
  ((((AlgHom.snd ℝ ℝ ℝ).prod (AlgHom.fst ℝ ℝ ℝ)).comp (AlgHom.fst ℝ (ℝ × ℝ) ℝ)).prod
    (AlgHom.snd ℝ (ℝ × ℝ) ℝ))

private def reset : Chart ⟶ Chart := swap ≫ drop ≫ sectionMap

private def split : IsSplitCoequalizer reset swap drop where
  rightSection := sectionMap
  leftSection := swap
  condition := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  rightSection_π := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  leftSection_bottom := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  leftSection_top := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)

private def destination : Pair ⟶ Stage := ofHom ((AlgHom.fst ℝ ℝ ℝ).prod
  ((Algebra.ofId ℝ (DualNumber ℝ)).comp (AlgHom.snd ℝ ℝ ℝ)))

private def body : Stage ⟶ Pair := ofHom ((AlgHom.fst ℝ ℝ (DualNumber ℝ)).prod
  ((TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp (AlgHom.snd ℝ ℝ (DualNumber ℝ))))

private def marker : Chart := ((2, 7), 11)

private def shapedLeg (j : WalkingParallelPair) :
    (parallelPair reset swap).obj j ⟶ (reductionFunctor ℝ).obj Stage :=
  ((infinitesimalShape.map (uliftYoneda.{1}.map (split.asCofork.ι.app j).op)).app (op (op Stage))
    ((shapeUnit.app (uliftYoneda.{1}.obj (op Pair))).app (op (op Stage))
      (ULift.up destination.op))).down.unop

example : IsLimit (uliftYoneda.{1}.mapCone split.asCofork.op) :=
  yonedaAlgebraCoconeIsLimit.{_, _, 1} split.asCofork split.isCoequalizer

example : reductionLift body (shapedLeg WalkingParallelPair.zero marker) = (7, 2) := by
  change reductionLift body (Ideal.Quotient.mk (nilradical Stage)
    (destination (drop (swap marker)))) = _
  exact reductionLift_mk body _

example : reductionLift body (shapedLeg WalkingParallelPair.one marker) = (2, 7) := by
  change reductionLift body (Ideal.Quotient.mk (nilradical Stage) (destination (drop marker))) = _
  exact reductionLift_mk body _

example : shapedLeg WalkingParallelPair.zero marker ≠ shapedLeg WalkingParallelPair.one marker := by
  intro h
  have hc := congrArg (fun a : (reductionFunctor ℝ).obj Stage ↦ (reductionLift body a).1) h
  change (reductionLift body (Ideal.Quotient.mk (nilradical Stage)
      (destination (drop (swap marker))))).1 =
    (reductionLift body (Ideal.Quotient.mk (nilradical Stage) (destination (drop marker)))).1 at hc
  rw [reductionLift_mk, reductionLift_mk] at hc
  have h' : (7 : ℝ) = 2 := hc
  norm_num at h'

example : (parallelPair reset swap).map WalkingParallelPairHom.left ≫
    shapedLeg WalkingParallelPair.one = shapedLeg WalkingParallelPair.zero :=
  shapeUnit_yoneda_coconeLeg_compatible.{_, _, 1} split.asCofork Stage destination
    WalkingParallelPairHom.left

example : ¬ IsReduced Stage := by
  intro h
  let := h
  have hnil : IsNilpotent ((0, DualNumber.eps) : Stage) :=
    ⟨2, Prod.ext (zero_pow (by decide)) DualNumber.eps_pow_two⟩
  exact one_ne_zero (congrArg (fun x : Stage ↦ x.2.snd) (IsReduced.eq_zero _ hnil))

example : IsIso (shapeUnit.app (uliftYoneda.{0}.obj
    (op (colimit (Functor.empty (CommAlgCat.{0} ℝ)))))) := by
  let F := Functor.empty (CommAlgCat.{0} ℝ)
  exact isIso_shapeUnit_yoneda_of_isColimit.{_, _, 0} (colimit.cocone F) (colimit.isColimit F)
    (fun j ↦ PEmpty.elim j.as)
