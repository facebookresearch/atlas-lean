/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoAtomEntropyWitness
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset Real Filter Set StatMech.Probability
open scoped BigOperators Topology

example := two_atom_entropy_witness.1 (1/4) ⟨by norm_num, by norm_num⟩

-- At `p = 1/4` the witness has squared entropy `(3/32) log 3` and twice its variance is `3/32`.
example : tpl_ent (1/4) ((1/4)^2) ((1-1/4)^2) = 3/32 * log 3 := by
  have h3 : log (9/16 : ℝ) = 2 * log 3 - 4 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (9:ℝ) = 3^2 by norm_num,
      show (16:ℝ) = 2^4 by norm_num, log_pow, log_pow]; push_cast; ring
  have h1 : log (1/16 : ℝ) = -(4 * log 2) := by
    rw [one_div, log_inv, show (16:ℝ) = 2^4 by norm_num, log_pow]; push_cast; ring
  have hm : log (3/16 : ℝ) = log 3 - 4 * log 2 := by
    rw [log_div (by norm_num) (by norm_num), show (16:ℝ) = 2^4 by norm_num, log_pow]
    push_cast; ring
  unfold tpl_ent
  rw [show ((1:ℝ)-1/4)^2 = 9/16 by norm_num, show ((1:ℝ)/4)^2 = 1/16 by norm_num,
    show (1-1/4:ℝ)*(1/16)+1/4*(9/16) = 3/16 by norm_num, h3, h1, hm]
  ring

example : 2 * ((1/4:ℝ)*(1-1/4)*((1-1/4)-1/4)^2) = 3/32 := by norm_num

-- Hence every valid coefficient at `p = 1/4` is at most `1 / log 3`.
example (c : ℝ)
    (hc : ∀ a b : ℝ, c * tpl_ent (1/4) (b^2) (a^2) ≤ 2*((1/4)*(1-1/4)*(a-b)^2)) :
    c ≤ 1 / log 3 := by
  have h := (two_atom_entropy_witness.1 (1/4) ⟨by norm_num, by norm_num⟩).2 c hc
  have e : 2*(1-2*(1/4:ℝ))/(log (1-1/4)-log (1/4)) = 1 / log 3 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  exact e ▸ h

-- The two one-sided limits, with explicit expected types.
example : Tendsto (fun p : ℝ => 2*(1-2*p)/(log (1-p)-log p)/(2/log (1/p))) (𝓝[>] 0) (𝓝 1) :=
  two_atom_entropy_witness.2.1

example : Tendsto (fun p : ℝ => 2*(1-2*p)/(log (1-p)-log p)) (𝓝[<] (1/2)) (𝓝 1) :=
  two_atom_entropy_witness.2.2
