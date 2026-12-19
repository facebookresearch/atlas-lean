/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FlatTailDictionaryBlock
import Mathlib.Tactic

open Finset Real InformationTheory

-- For three distinct masses, making the smallest and largest share a flat
-- escape suffix is not optimal among two-symbol tails.
example : let p := fun i : Fin 3 => ((i:ℝ)+1)/6
    let S : Finset (Fin 3) := {0,2}
    let E := fun T : Finset (Fin 3) => ∑ i ∈ T,p i*log (p i/((∑ j ∈ T,p j)/(T.card:ℝ)))
    ¬∀ T : Finset (Fin 3),T.card=S.card → E S≤E T := by
  intro p S E best
  have h := (flat_tail_dictionary_block p (fun i => by dsimp [p]; positivity) S
    (by exact ⟨0,by simp [S]⟩)).2.2 best
  have bad := h.2 0 (by simp [S]) 2 (by simp [S]) 1 (by norm_num [p]) (by norm_num [p])
  norm_num [S] at bad
