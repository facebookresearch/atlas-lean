/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MultitypeBirthDeath
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

open Domains.Biology.Phylogenetics.MultitypeBirthDeath Set
open scoped NNReal

namespace MultitypeBirthDeathTest

private def twoTypes : Rates (Fin 2) where
  birth i j := if i = 0 ∧ j = 1 then 2 else 0
  death := fun _ => 1
  sampling := fun _ => 3
  migration i j := if i = 0 ∧ j = 1 then 4 else 0
  migration_self i := by fin_cases i <;> decide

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

end MultitypeBirthDeathTest
