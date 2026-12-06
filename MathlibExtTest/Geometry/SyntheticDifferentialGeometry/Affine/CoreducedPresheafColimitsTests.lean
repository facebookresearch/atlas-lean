/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.CoreducedPresheafColimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! A coproduct descent on a nonreduced stage, along a swap of two factors. -/

open CategoryTheory Limits Opposite SyntheticDifferentialGeometry.Affine

noncomputable section

private abbrev sections : ReducedPresheaf.{0} where
  obj W := W.unop.unop.obj
  map f := TypeCat.ofHom (f.unop.unop.hom)

private abbrev singleton : ReducedPresheaf.{0} := (Functor.const _).obj PUnit

private def twice : sections ⟶ sections where
  app W := TypeCat.ofHom fun (a : W.unop.unop.obj) ↦ a + a
  naturality := by
    intro U V f
    ext a
    exact (f.unop.unop.hom.hom.map_add a a).symm

private def seven : singleton ⟶ sections where
  app W := TypeCat.ofHom fun _ ↦ (7 : W.unop.unop.obj)
  naturality := by
    intro U V f
    ext x
    exact (map_ofNat (f.unop.unop.hom.hom) 7).symm

private abbrev D := pair (extendCoreduced.obj sections) (extendCoreduced.obj singleton)
private abbrev F := D ⋙ shapeMonad.fixedPointInclusion
private abbrev G := D ⋙ restrictCoreduced
private abbrev left : Discrete WalkingPair := ⟨WalkingPair.left⟩
private abbrev right : Discrete WalkingPair := ⟨WalkingPair.right⟩

private def target : Cocone F where
  pt := extendFromReduced.obj sections
  ι := Discrete.natTrans fun
    | ⟨WalkingPair.left⟩ => extendFromReduced.map twice
    | ⟨WalkingPair.right⟩ => extendFromReduced.map seven

private abbrev A := DualNumber ℝ × DualNumber ℝ
private abbrev stage := CommAlgCat.of ℝ A
private abbrev U : Locusᵒᵖ := op (op stage)
private abbrev Ared := (CommAlgCat.reductionFunctor ℝ).obj stage
private abbrev q : A → Ared := Ideal.Quotient.mk (nilradical stage)

private def swap : stage ⟶ stage :=
  CommAlgCat.ofHom ((AlgHom.snd ℝ (DualNumber ℝ) (DualNumber ℝ)).prod
    (AlgHom.fst ℝ (DualNumber ℝ) (DualNumber ℝ)))

private abbrev restriction : U ⟶ U := swap.op.op

example : swap ≠ 𝟙 stage := by
  intro h
  have hv := congrArg (fun f : stage ⟶ stage ↦ (f.hom ((1, 2) : A)).1.fst) h
  change (2 : ℝ) = 1 at hv
  norm_num at hv

example : (DualNumber.eps : DualNumber ℝ) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg TrivSqZeroExt.snd h)

private abbrev start : (F.obj left).obj U := q (1, 2)

private lemma restricted_start : (F.obj left).map restriction start = q (2, 1) := by
  change (CommAlgCat.reductionFunctor ℝ).map swap (q (1, 2)) = _
  exact CommAlgCat.reductionMap_mk swap _

private lemma target_left_value : (target.ι.app left).app U (q (2, 1)) = q (4, 2) := by
  change q (2, 1) + q (2, 1) = q (4, 2)
  have h : ((2, 1) : A) + (2, 1) = (4, 2) := by
    apply Prod.ext <;> norm_num
  exact (map_add (Ideal.Quotient.mk (nilradical stage)) ((2, 1) : A) ((2, 1) : A)).symm.trans
    (congrArg q h)

-- The reduced stage distinguishes the two orders, even after descent.
example : q (4, 2) ≠ q (2, 4) := by
  let fstReal : stage ⟶ CommAlgCat.of ℝ ℝ :=
    CommAlgCat.ofHom ((TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp
      (AlgHom.fst ℝ (DualNumber ℝ) (DualNumber ℝ)))
  intro h
  have hv := congrArg (fun x : Ared ↦ CommAlgCat.reductionLift fstReal x) h
  change (4 : ℝ) = 2 at hv
  norm_num at hv

private abbrev d := colimit.cocone G
private abbrev lifted := extendReducedCocone D d
private abbrev liftedIsColimit := isColimit_extendReducedCocone D d (colimit.isColimit G)

-- The ambient leg is transported to the leg of the actual extended reduced-stage colimit.
example : (colimitIsoExtendReduced D).hom.app U ((colimit.ι F left).app U start) =
    (lifted.ι.app left).app U start := by
  exact congrArg (fun f : F.obj left ⟶ lifted.pt ↦ f.app U start)
    (colimit_ι_comp_colimitIsoExtendReduced D left)

-- Descent of the extended reduced-stage colimit reads the swapped section, then doubles it.
example : (liftedIsColimit.desc target).app U
    (lifted.pt.map restriction ((lifted.ι.app left).app U start)) = q (4, 2) := by
  have hn := congrArg (fun f : (F.obj left).obj U ⟶ lifted.pt.obj U ↦ f start)
    ((lifted.ι.app left).naturality restriction)
  change (lifted.ι.app left).app U ((F.obj left).map restriction start) =
    lifted.pt.map restriction ((lifted.ι.app left).app U start) at hn
  rw [← hn, restricted_start]
  exact (congrArg (fun f : F.obj left ⟶ target.pt ↦ f.app U (q (2, 1)))
    (liftedIsColimit.fac target left)).trans target_left_value

-- The second leg is a different reduced presheaf and its descent has a different value.
example : (liftedIsColimit.desc target).app U ((lifted.ι.app right).app U PUnit.unit) =
    (7 : Ared) := by
  exact congrArg (fun f : F.obj right ⟶ target.pt ↦ f.app U PUnit.unit)
    (liftedIsColimit.fac target right)
