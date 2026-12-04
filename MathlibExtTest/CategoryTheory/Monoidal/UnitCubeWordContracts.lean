/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.ModelCategory.OriginalUnitCubeBarLatching
import MathlibExt.CategoryTheory.Monoidal.ProperSubsetCubeBoundary
import MathlibExt.CategoryTheory.Reedy.InitialLatchingCorner

set_option autoImplicit false
noncomputable section

universe uC uD uE vC vD vE

open CategoryTheory Limits MonoidalCategory Monad Opposite
open Monad.BarTensorPowerWords
open scoped CategoryTheory.MonObj Simplicial

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  (M : C) [MonObj M]

example {n : ℕ} (i : Fin (n + 1)) (X : C) :
    (insertion M i.rev ▷ X) ≫ (powerActionIso M (n + 1) X).hom =
      (powerActionIso M n X).hom ≫ barEtaAtPos (tensorMonad M) n i X :=
  insertion_bar_intertwines M i X

example {n k : ℕ} (w : SimplexCategory.EpiDegeneracyWord n k) (X : C) :
    (powerWordMap M w ▷ X) ≫ (powerActionIso M n X).hom =
      (powerActionIso M k X).hom ≫ BarDegeneracyWord.powerMap (tensorMonad M) w X :=
  powerWordMap_intertwines M w X

example {n : ℕ} (S : Finset (Fin n)) :
    (FiniteCube.tensorCube (fun _ : Fin n => η[M])).map
        (homOfLE (Finset.subset_univ S)) ≫
      eqToHom (FiniteCube.tensorCube_obj_univ (fun _ : Fin n => η[M])) =
        (BarUnitErase.eraseIso M S).hom ≫ Monad.BarCutPowerRecursion.fill M S :=
  BarUnitErase.unitCubeTopMap_eq_word M S

variable {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
  (R : RightModule (tensorMonad M) D) (L : LeftModule E (tensorMonad M))

example {n k : ℕ} (w : SimplexCategory.EpiDegeneracyWord n k) :
    wordTransformation M R L w ≫ (carrierIso M R L n).hom =
      (carrierIso M R L k).hom ≫ (twoSidedBar (tensorMonad M) R L).map w.toSimplex.op :=
  wordTransformation_bar M R L w

variable [HasColimitsOfSize.{0, 0} D]

example (n : ℕ) (S : OriginalUnitCubeBarLatching.CutIndex n) :
    colimit.ι (OriginalUnitCubeBarLatching.diagram M R L n) S ≫
        OriginalUnitCubeBarLatching.boundaryMap M R L n =
      OriginalUnitCubeBarLatching.topLeg M R L S :=
  OriginalUnitCubeBarLatching.boundaryMap_ι M R L n S

example (n : ℕ) :
    (OriginalUnitCubeBarLatching.latchingArrowIso M R L n).hom.right =
      (OriginalUnitCubeBarLatching.terminalIso M R L n).hom := rfl

example : Nonempty
    (Arrow.mk (OriginalUnitCubeBarLatching.boundaryMap M R L 0) ≅
      Arrow.mk (SimplicialObject.latchingMap (twoSidedBar (tensorMonad M) R L) 0)) :=
  ⟨OriginalUnitCubeBarLatching.latchingArrowIso M R L 0⟩

section ReedyCorner

universe uJ vJ uDegree uA vA

variable {J : Type uJ} [Category.{vJ} J]
  {Degree : Type uDegree} [LinearOrder Degree] [WellFoundedLT Degree]
  (r : ReedyStructure J Degree) {A : Type uA} [Category.{vA} A]
  [HasInitial A] [HasPushouts A] [∀ j, HasColimitsOfShape (r.Latching j) A]

example (Y : J ⥤ A) (j : J) : Nonempty
    (Arrow.mk (ReedyStructure.latchingMap r Y j) ≅
      Arrow.mk (ReedyStructure.latchingCorner r (initial.to Y) j)) :=
  ⟨ReedyStructure.initialLatchingCornerArrowIso r Y j⟩

end ReedyCorner
