/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.Functoriality
import Mathlib.Tactic.NormNum

/-!
Endpoint evaluations on C([0,1],ℂ) are distinct homomorphisms connected by a nonconstant
point-norm homotopy. On the coordinate function, reversal takes 1/4 to 3/4, and gluing
the path with its reverse has values 1/2, 1 and 1/2 at 1/4, 1/2 and 3/4.
Both ordinary and asymptotic homotopy classes are tested, including precomposition by
constant paths and postcomposition by the diagonal homomorphism into ℂ × ℂ.
-/

set_option autoImplicit false

open ContinuousMap.IntervalGluing

noncomputable section

namespace ConcreteAsymptoticHomotopy

private def coordinate : C(unitInterval, ℂ) :=
  ⟨fun s => ((s : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

private def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private def threeQuarters : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

private def evaluation (s : unitInterval) : C(unitInterval, ℂ) →⋆ₙₐ[ℂ] ℂ :=
  ContinuousMap.evalNonUnitalStarAlgHom s

private def path : AsymptoticMorphism.Homotopy
    (AsymptoticMorphism.ofHom (evaluation 0))
    (AsymptoticMorphism.ofHom (evaluation 1)) where
  family := AsymptoticMorphism.ofHom (NonUnitalStarAlgHom.id ℂ C(unitInterval, ℂ))
  start := by intro t f; rfl
  finish := by intro t f; rfl

example : evaluation 0 ≠ evaluation 1 := by
  intro h
  have hv : (0 : ℂ) = 1 := DFunLike.congr_fun h coordinate
  norm_num at hv

example (t : AsymptoticTime) : path.family t coordinate quarter = (1 / 4 : ℂ) := by
  change (((1 / 4 : ℝ)) : ℂ) = (1 / 4 : ℂ)
  norm_num

example (t : AsymptoticTime) :
    (AsymptoticMorphism.Homotopy.refl
      (AsymptoticMorphism.ofHom (evaluation 0))).family t coordinate quarter = 0 := by
  change coordinate 0 = 0
  rfl

example (t : AsymptoticTime) : path.symm.family t coordinate quarter = (3 / 4 : ℂ) := by
  change (((1 - (quarter : ℝ) : ℝ)) : ℂ) = (3 / 4 : ℂ)
  norm_num [quarter]

example (t : AsymptoticTime) :
    ((path.pairFamily path.symm t coordinate : MatchingPaths ℂ) :
      C(unitInterval, ℂ) × C(unitInterval, ℂ)).1 quarter = (1 / 4 : ℂ) ∧
    ((path.pairFamily path.symm t coordinate : MatchingPaths ℂ) :
      C(unitInterval, ℂ) × C(unitInterval, ℂ)).2 quarter = (3 / 4 : ℂ) := by
  constructor
  · change (((quarter : ℝ)) : ℂ) = (1 / 4 : ℂ)
    norm_num [quarter]
  · change (((1 - (quarter : ℝ) : ℝ)) : ℂ) = (3 / 4 : ℂ)
    norm_num [quarter]

example (t : AsymptoticTime) :
    (path.trans path.symm).family t coordinate quarter = (1 / 2 : ℂ) := by
  change glue (path.pairFamily path.symm t coordinate) quarter = (1 / 2 : ℂ)
  rw [glue_apply, dif_pos (show (quarter : ℝ) ≤ 1 / 2 by norm_num [quarter])]
  change (((2 * (quarter : ℝ) : ℝ)) : ℂ) = (1 / 2 : ℂ)
  norm_num [quarter]

example (t : AsymptoticTime) :
    (path.trans path.symm).family t coordinate half = 1 := by
  change glue (path.pairFamily path.symm t coordinate) half = 1
  rw [glue_apply, dif_pos (show (half : ℝ) ≤ 1 / 2 by norm_num [half])]
  change (((2 * (half : ℝ) : ℝ)) : ℂ) = 1
  norm_num [half]

example (t : AsymptoticTime) :
    (path.trans path.symm).family t coordinate threeQuarters = (1 / 2 : ℂ) := by
  change glue (path.pairFamily path.symm t coordinate) threeQuarters = (1 / 2 : ℂ)
  rw [glue_apply, dif_neg (show ¬ (threeQuarters : ℝ) ≤ 1 / 2 by norm_num [threeQuarters])]
  change (((1 - (2 * (threeQuarters : ℝ) - 1) : ℝ)) : ℂ) = (1 / 2 : ℂ)
  norm_num [threeQuarters]

private theorem endpoint_classes :
    NonUnitalStarAlgHom.mkHomotopyClass (evaluation 0) =
      NonUnitalStarAlgHom.mkHomotopyClass (evaluation 1) :=
  (NonUnitalStarAlgHom.mkHomotopyClass_eq_iff _ _).2
    (ContinuousMap.evalZero_homotopic_evalOne ℂ)

example : AsymptoticMorphism.mkClass (AsymptoticMorphism.ofHom (evaluation 0)) =
    AsymptoticMorphism.mkClass (AsymptoticMorphism.ofHom (evaluation 1)) :=
  (AsymptoticMorphism.mkClass_eq_mkClass_iff _ _).2 ⟨path⟩

example : AsymptoticMorphism.ofHomClass
      (NonUnitalStarAlgHom.mkHomotopyClass (evaluation 0)) =
    AsymptoticMorphism.ofHomClass
      (NonUnitalStarAlgHom.mkHomotopyClass (evaluation 1)) :=
  congrArg AsymptoticMorphism.ofHomClass endpoint_classes

example : NonUnitalStarAlgHom.precompClass (constantHom ℂ)
    (NonUnitalStarAlgHom.mkHomotopyClass (evaluation 1)) =
      NonUnitalStarAlgHom.mkHomotopyClass (NonUnitalStarAlgHom.id ℂ ℂ) := by
  rw [NonUnitalStarAlgHom.precompClass_mk]
  rfl

example : AsymptoticMorphism.precompClass (constantHom ℂ)
    (AsymptoticMorphism.mkClass (AsymptoticMorphism.ofHom (evaluation 1))) =
      AsymptoticMorphism.mkClass (AsymptoticMorphism.ofHom (NonUnitalStarAlgHom.id ℂ ℂ)) := by
  rw [AsymptoticMorphism.precompClass_mk, AsymptoticMorphism.precomp_ofHom]
  rfl

private def diagonal : ℂ →⋆ₙₐ[ℂ] (ℂ × ℂ) where
  toFun z := (z, z)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

example : NonUnitalStarAlgHom.postcompClass diagonal
      (NonUnitalStarAlgHom.mkHomotopyClass (evaluation 0)) =
    NonUnitalStarAlgHom.postcompClass diagonal
      (NonUnitalStarAlgHom.mkHomotopyClass (evaluation 1)) :=
  congrArg (NonUnitalStarAlgHom.postcompClass diagonal) endpoint_classes

example : AsymptoticMorphism.ofHomClass
      (NonUnitalStarAlgHom.postcompClass diagonal
        (NonUnitalStarAlgHom.mkHomotopyClass (evaluation 1))) =
    AsymptoticMorphism.postcompClass diagonal
      (AsymptoticMorphism.ofHomClass
        (NonUnitalStarAlgHom.mkHomotopyClass (evaluation 1))) :=
  AsymptoticMorphism.ofHomClass_postcomp _ diagonal

end ConcreteAsymptoticHomotopy
