/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SlidingSignalOverlapDivergence
import Mathlib.Tactic

open Finset InformationTheory

-- Two possible adjacent length-two runs overlap at one site. With fair null bits
-- and a planted run of ones, their equal mixture has divergence two, not 3/2
-- (the value that dropping the off-diagonal excess terms would give).
example : let S := fun i : Fin 2 => univ.filter fun j : Fin 3 => i.val ≤ j.val ∧ j.val < i.val+2
    let L := fun (i : Fin 2) (x : Fin 3 → Bool) => ∏ j,if j∈S i then
      (if x j then (1:ℝ)/(1/2) else (1-1)/(1-1/2)) else 1
    let E := fun F : (Fin 3 → Bool) → ℝ => ∑ x,(∏ j,if x j then (1/2:ℝ) else 1-1/2)*F x
    E (fun x => ((∑ i : Fin 2,(1/2)*L i x)-1)^2)=2 := by
  intro S L E
  have h := (sliding_signal_overlap_divergence 2 2 (1/2) 1 ⟨by norm_num,by norm_num⟩
    (fun _ => 1/2) (by norm_num [Fin.sum_univ_two])).2.2
  change E _ = _ at h; rw [h]; norm_num [Fin.sum_univ_two]
