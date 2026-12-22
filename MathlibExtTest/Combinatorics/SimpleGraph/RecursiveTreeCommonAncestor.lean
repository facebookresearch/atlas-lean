/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.RecursiveTreeCommonAncestor
import Mathlib.Tactic.NormNum

/-! # The common ancestor of the two latest arrivals among five vertices -/

noncomputable section
open Finset Filter Topology
open MathlibExt.Combinatorics.RecursiveTreeCommonAncestor
namespace MathlibExtTest.RecursiveTreeCommonAncestor

-- Zero-based labels 3 and 4 are labels 4 and 5 in the one-based convention.
private def L (t : Table 4) := lca t 3 4
private def H (t : Table 4) := depth t (L t)
private def labels (k : Fin 5) := (univ.filter fun t : Table 4 ↦ L t = k).card
private def levels (h : ℕ) := (univ.filter fun t : Table 4 ↦ H t = h).card
private lemma counts : Fintype.card (Table 4) = 24 ∧
    labels 0 = 12 ∧ labels 1 = 4 ∧ labels 2 = 2 ∧ labels 3 = 6 ∧ labels 4 = 0 ∧
    levels 0 = 12 ∧ levels 1 = 7 ∧ levels 2 = 4 ∧ levels 3 = 1 := by decide +kernel

-- These counts are from the concrete parent chains. In particular the two
-- marginal distributions are different, and the variables are not independent.
example : average (fun t : Table 4 ↦ if H t = 2 then (1 : ℝ) else 0) = 1 / 6 ∧
    average (fun t : Table 4 ↦ if L t = 3 then (1 : ℝ) else 0) = 1 / 4 ∧
    average (fun t : Table 4 ↦ if L t = 3 ∧ H t = 2 then (1 : ℝ) else 0) = 1 / 8 := by
  have lev : levels 2 = 4 := counts.2.2.2.2.2.2.2.2.1
  have lab : labels 3 = 6 := counts.2.2.2.2.1
  have both : (univ.filter fun t : Table 4 ↦ L t = 3 ∧ H t = 2).card = 3 := by decide +kernel
  simp only [average, sum_boole]; change (levels 2 : ℝ) / _ = _ ∧ (labels 3 : ℝ) / _ = _ ∧ _
  rw [lev, lab, both]; norm_num [Nat.factorial]

example : average (fun t : Table 4 ↦ (H t : ℝ)) = 3 / 4 ∧
    average (fun t : Table 4 ↦ (2 : ℝ) ^ H t) = 25 / 12 := by
  have a := common_depth_mean (n := 4) 3 4 (by decide)
  have b := common_depth_two (n := 4) 3 4 (by decide)
  change average (fun t : Table 4 ↦ (H t : ℝ)) = 1 - 1 / (3 + 1) at a
  change average (fun t : Table 4 ↦ (2 : ℝ) ^ H t) = ∑ r ∈ range 4, 1 / (r + 1 : ℝ) at b
  norm_num [sum_range_succ] at a b; exact ⟨a, b⟩

-- Fix the parents above label 3. Label 4 attaches to 3 in both tables, so the
-- LCA stays 3 even as changing earlier choices turns a star branch into a chain.
private def shallow : Table 4 := (((((), 0), 0), 0), 3)
private def deep : Table 4 := (((((), 0), 1), 2), 3)
example : L shallow = 3 ∧ H shallow = 1 ∧ L deep = 3 ∧ H deep = 3 := by decide +kernel
example : (graph deep).IsTree ∧ (graph deep).dist 3 0 = 3 := by
  exact ⟨graph_isTree _, (depth_eq_dist deep 3).symm.trans (by decide +kernel)⟩

-- An admissible sequence for the geometric limit: at size m+2 take the two
-- newest vertices. Depth two has limiting probability 1/8, not its finite 1/6.
example : ∃ i j : (m : ℕ) → Fin (m + 2), (∀ m, i m < j m) ∧
    Tendsto (fun m ↦ average (fun t : Table (m + 1) ↦
      if depth t (lca t (i m) (j m)) = 2 then (1 : ℝ) else 0)) atTop (𝓝 (1 / 8)) := by
  let i (m : ℕ) : Fin (m + 2) := ⟨m, by omega⟩
  let j (m : ℕ) : Fin (m + 2) := ⟨m + 1, by omega⟩
  have h (m) : i m < j m := Nat.lt_succ_self _
  have lim := common_depth_limit (fun m ↦ m + 1) i j h tendsto_id 2
  refine ⟨i, j, h, ?_⟩; norm_num at lim; exact lim

end MathlibExtTest.RecursiveTreeCommonAncestor
