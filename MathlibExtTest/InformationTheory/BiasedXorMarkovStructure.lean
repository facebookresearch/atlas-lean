/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BiasedXorMarkovStructure
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- One fair input masks the biased bit from the output, but not conversely. The
-- pair of inputs remains dependent even after one learns that their XOR is false.
example : let B := fun (p : ℝ) (i : Bool) => if i then p else 1-p
    let P := fun x z y : Bool => if y = (x ^^ z) then B (1/2) x * B (1/3) z else 0
    let ind := fun t : Bool → Bool → ℝ => ∀ i j, t i j = (∑ k, t i k)*(∑ k, t k j)
    ind (fun z y => ∑ x, P x z y) ∧ ¬ind (fun x y => ∑ z, P x z y) ∧
      P false false false * P true true false ≠ P false true false * P true false false := by
  intro B P ind
  have h := biased_xor_markov_structure (1/2) (1/3)
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩
  refine ⟨h.2.2.1.mpr rfl, fun e => ?_, ?_⟩
  · have := h.2.1.mp e; norm_num at this
  · exact sub_ne_zero.mp (h.2.2.2 false).2.2
