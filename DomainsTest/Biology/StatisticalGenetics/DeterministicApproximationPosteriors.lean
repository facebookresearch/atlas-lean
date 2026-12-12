/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.DeterministicApproximationPosteriors
import Mathlib.Tactic.NormNum

open Finset StatisticalGenetics.DAP

-- The null model is the whole prior on an empty locus.
example : configurationPrior (fun _ : Fin 0 => 7) ∅ = 1 := by simp [configurationPrior]

-- With two equally likely additions the conditional screen ties, including at its boundary 1/2.
example (i : Fin 2) : conditionalScreen (fun _ => 1) ∅ i = 1 / 2 := by
  norm_num [conditionalScreen, Fin.sum_univ_two]

-- An SNP already in the conditioning model is not an eligible addition.
example : conditionalScreen (fun _ => 1) ({0} : Finset (Fin 2)) 0 = 0 := by simp [conditionalScreen]

-- A threshold above one does not remove any of the three singletons from the exhaustive start.
example : (exploredStratum (fun _ : Fin 3 => 0) (fun _ => 1) 2 1).card = 3 := by
  rw [exploredStratum_of_le_one _ _ _ le_rfl, card_powersetCard]
  decide

-- Starting with mass 6 at size 1, the two successive estimated masses are 6 and 2.
example : predictedMass 3 1 1 6 1 = 6 ∧ predictedMass 3 1 1 6 2 = 2 := by
  norm_num [predictedMass]

-- Empty locus: the adaptive correction has no tail and the null event has posterior one.
example : (adaptiveSearch (fun _ : Fin 0 => 0) (fun _ => 1) 2 none).2 = 0 := by
  simp [adaptiveSearch]
