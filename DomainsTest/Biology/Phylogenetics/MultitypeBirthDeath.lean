/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MultitypeBirthDeath
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open Domains.Biology.Phylogenetics.MultitypeBirthDeath Set
open scoped NNReal

namespace MultitypeBirthDeathTest

private def twoTypes : Rates (Fin 2) where
  birth i j := if i = 0 ∧ j = 1 then 2 else 0
  death := fun _ => 1
  sampling := fun _ => 3
  migration i j := if i = 0 ∧ j = 1 then 4 else 0
  migration_self i := ite_eq_right (fun h : i = 0 ∧ i = 1 =>
    (zero_ne_one : (0 : Fin 2) ≠ 1) (h.1.symm.trans h.2))

-- At a mixed corner of the unit square, migration out of type zero is positive.
example : twoTypes.noSampleField (fun i => if i = 0 then 0 else 1) 0 = 5 := by
  norm_num [Rates.noSampleField, Rates.totalRate, twoTypes, Fin.sum_univ_two]

-- When both no-sample coordinates equal one, only sampling removes probability mass.
example : twoTypes.noSampleField (fun _ => 1) 0 = -3 := by
  norm_num [Rates.noSampleField, Rates.totalRate, twoTypes, Fin.sum_univ_two]

-- With g₀ = 0 only the migrating and newborn type-one lineages can carry the edge.
example : twoTypes.densityField (fun i => if i = 0 then 1 / 2 else 0)
    (fun i => if i = 0 then 0 else 2) 0 = 10 := by
  norm_num [Rates.densityField, Rates.totalRate, twoTypes, Fin.sum_univ_two]

-- A density, unlike a probability, can exceed one, and the tip's recorded type matters.
example : (EdgeEnd.serialLeaf (0 : Fin 2)).boundary twoTypes 1 (fun _ => 0) (fun _ => 0) 0 = 3 ∧
    (EdgeEnd.serialLeaf (0 : Fin 2)).boundary twoTypes 1 (fun _ => 0) (fun _ => 0) 1 = 0 := by
  norm_num [EdgeEnd.boundary, twoTypes]

-- Distinct daughters distinguish the two assignments in the boundary sum.
example : (EdgeEnd.split (fun i : Fin 2 => if i = 0 then 2 else 3)
    (fun i : Fin 2 => if i = 0 then 5 else 7)).boundary twoTypes 0 (fun _ => 0) (fun _ => 0) 0 =
      58 := by
  norm_num [EdgeEnd.boundary, twoTypes, Fin.sum_univ_two]

-- Removal after a sample affects the removal intensity but not the serial sampling fraction.
example : twoTypes.reproductionRatio 1 0 1 = some (1 / 2) ∧
    twoTypes.samplingFraction 0 = some (3 / 4) := by
  norm_num [Rates.reproductionRatio, Rates.removalIntensity, Rates.samplingFraction, twoTypes]

-- The present-day boundary is a point mass at the recorded type when its sampling is certain.
example : (EdgeEnd.presentLeaf (1 : Fin 2)).boundary twoTypes 0 (fun _ => 1) (fun _ => 0) 1 = 1 ∧
    (EdgeEnd.presentLeaf (1 : Fin 2)).boundary twoTypes 0 (fun _ => 1) (fun _ => 0) 0 = 0 := by
  norm_num [EdgeEnd.boundary]

-- At certain removal a sampled ancestor cannot have a continuing edge, even at positive weight.
example : (EdgeEnd.sampledAncestor (0 : Fin 2) (fun _ => 7)).boundary twoTypes 1
    (fun _ => 0) (fun _ => 0) 0 = 0 := by
  norm_num [EdgeEnd.boundary]

-- The root mixture of (0, 4) with type weights (1/4, 3/4) is 3, not a probability.
example : rootWeightedSum (ι := Fin 2)
    ⟨fun i => if i = 0 then 1 / 4 else 3 / 4, by norm_num [Fin.sum_univ_two]⟩
    (fun i => if i = 0 then 0 else 4) = 3 := by
  norm_num [rootWeightedSum, Fin.sum_univ_two]

-- The edge boundary supplies the exact sign hypothesis for the root mixture.
example (h : {w : Fin 2 → ℝ≥0 // ∑ i, w i = 1}) :
    0 ≤ rootWeightedSum h ((EdgeEnd.serialLeaf 0).boundary twoTypes 1 (fun _ => 0) (fun _ => 0)) :=
  rootDensity_nonneg h ((EdgeEnd.serialLeaf 0).boundary_nonneg twoTypes 1 (fun _ => 0) (fun _ => 0))

end MultitypeBirthDeathTest
