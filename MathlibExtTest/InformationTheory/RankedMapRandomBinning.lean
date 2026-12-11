/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RankedMapRandomBinning
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- Four equiprobable symbols competing for two bins. Averaging optimal success over
-- all sixteen bin assignments gives 15/32, not the noiseless best allocation's 1/2.
example : ∃ g : (Fin 4 → Fin 2) → Fin 2 → Fin 4,
    (∑ c : Fin 4 → Fin 2, ∑ i, if g c (c i)=i then (1/4:ℝ) else 0)/16 = 15/32 := by
  obtain ⟨g,_,_,h⟩ := ranked_map_random_binning (n := 4) (m := 2) (by decide) (by decide)
    (fun _ => (1/4:ℝ)) (fun _ _ _ => le_rfl)
  refine ⟨g,?_⟩
  convert h using 1
  · norm_num
  · norm_num [Fin.sum_univ_succ]
