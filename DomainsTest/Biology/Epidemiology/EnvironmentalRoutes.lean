/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.EnvironmentalRoutes
import Mathlib.Tactic.NormNum

open WantedExt.Biology.DirectEnvironmentalReproductionWanted
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

-- Unit rates and equal branching fractions, with variable transmission intensities.
private noncomputable def model (b e : ℝ) : Params :=
  ⟨1, 1, 1, b, 1, e, 1, 1, 1 / 2, 1, 1, 1 / 2, 1, 1, 1, 1, 1⟩

private theorem intensity (b e : ℝ) (hb : 0 < b) (he : 0 < e) :
    R0 (model b e).newInfectionMatrix (model b e).transitionMatrix = 11 / 48 * (b + e) := by
  rw [R0_expanded _ (by norm_num [Admissible, model, hb, he])]
  norm_num [Params.Q₁, Params.X₁, Params.T₁, Params.C₁, Params.Y₁, model]
  ring

-- With equal transmission intensities, the two routes together cross the threshold
-- between two and three units of transmission per route.
example : R0 (model 2 2).newInfectionMatrix (model 2 2).transitionMatrix < 1 ∧
    1 < R0 (model 3 3).newInfectionMatrix (model 3 3).transitionMatrix := by
  rw [intensity 2 2 (by norm_num) (by norm_num), intensity 3 3 (by norm_num) (by norm_num)]
  norm_num

-- The equilibrium identity needs no lower bound on transmission intensities.
example : (model 0 0).field (model 0 0).diseaseFree = 0 :=
  field_diseaseFree _ (by norm_num [model])
