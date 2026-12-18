/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.B2Index

open Finset Real Domains.Biology.Phylogenetics.B2Index

namespace DomainsTest.Biology.Phylogenetics.B2Index

/-! ### The cherry: a rooted phylogenetic network and a rooted tree -/

-- The cherry is a rooted phylogenetic network with root `none`, so the hypotheses of the
-- definition's probabilistic reading are satisfiable.
example : IsRootedNetwork cherry none := .of_isRootedTree cherry_isRootedTree

-- The tree formula evaluates on the cherry to `log₂ 2 = 1`, the value of its `B₂` index.
example : b2Index cherry none = 1 := by
  classical
  rw [(b2Index_eq_sum_of_isRootedTree cherry_isRootedTree).2]
  have hint : cherry.leavesᶜ = {none} := by decide
  have hanc : (univ.filter fun u => Relation.TransGen cherry.Adj u none) = ∅ := by
    rw [filter_eq_empty_iff]
    intro u _ h
    obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.mp h
    exact cherry_isRootedTree.2.1 b hb
  have hcard : #{w | cherry.Adj none w} = 2 := by decide
  rw [hint, sum_singleton, hanc, prod_empty, hcard, Nat.cast_ofNat, logb_self_eq_one one_lt_two,
    one_mul]

-- The same value from the definition.
example : b2Index cherry none = 1 := b2Index_cherry

-- The `B₂` index of the cherry equals the Shannon entropy of its exit distribution.
example : b2Index cherry none = InformationTheory.shannonEntropy
    (exitDistribution cherry cherry_isRootedTree.1 none) :=
  b2Index_eq_shannonEntropy _ _ _

/-! ### Grafting and the root join -/

-- Grafting a cherry at a leaf of a cherry gives the caterpillar with three leaves:
-- `B₂ = 1 + (1 / 2) * 1`.
example : b2Index (graft cherry (some false) cherry none) (.inl none) = 3 / 2 := by
  rw [b2Index_graft cherry_isRootedTree.1 cherry_isRootedTree.1 (by decide)
    cherry_isRootedTree.2.1, b2Index_cherry, visitProb_cherry]
  norm_num

-- The root join of two cherries is the balanced tree with four leaves: `B₂ = (1 + 1) / 2 + 1`.
example : b2Index (rootJoin cherry none cherry none) (.inl (.inl none)) = 2 := by
  rw [b2Index_rootJoin cherry_isRootedTree.1 cherry_isRootedTree.1 cherry_isRootedTree.2.1
    cherry_isRootedTree.2.1, b2Index_cherry]
  norm_num

/-! ### A network with a reticulation

Root `0` with children `1` and `2`; `1` has children `3` and `4`, and `2` has the single child
`4`, a reticulation. The walk stops at `3` with probability `1 / 4` and at `4` with probability
`1 / 4 + 1 / 2`, and `B₂ = 2 - (3 / 4) log₂ 3`, while the sum of `p_v log₂ d⁺(v)` over the
internal vertices is `3 / 2`. -/

def reticulated : Digraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
    (i = 2 ∧ j = 4)

instance instDecidableRelReticulatedAdj : DecidableRel reticulated.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
    (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4)))

theorem reticulated_isRootedNetwork : IsRootedNetwork reticulated 0 where
  isAcyclic := by
    have hlt : ∀ u w : Fin 5, reticulated.Adj u w → u < w := by decide
    have key : ∀ {u w : Fin 5}, Relation.TransGen reticulated.Adj u w → u < w := by
      intro u w h
      induction h with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact ih.trans (hlt _ _ h)
    exact fun v h => lt_irrefl v (key h)
  root_no_parent := by decide
  reachable v := by
    have h01 : reticulated.Adj 0 1 := by decide
    have h02 : reticulated.Adj 0 2 := by decide
    have h13 : reticulated.Adj 1 3 := by decide
    have h14 : reticulated.Adj 1 4 := by decide
    fin_cases v
    · exact .refl
    · exact .single h01
    · exact .single h02
    · exact (Relation.ReflTransGen.single h01).tail h13
    · exact (Relation.ReflTransGen.single h01).tail h14

theorem visitProb_reticulated :
    visitProb reticulated 0 = ![1, 1 / 2, 1 / 2, 1 / 4, 3 / 4] := by
  funext w
  refine (visitProb_unique reticulated_isRootedNetwork.isAcyclic _ (fun v => ?_) w).symm
  have h0 : #{x : Fin 5 | x = 1 ∨ x = 2} = 2 := by decide
  have h1 : #{x : Fin 5 | x = 3 ∨ x = 4} = 2 := by decide
  have h2 : #{x : Fin 5 | x = 4} = 1 := by decide
  fin_cases v <;> simp [Fin.sum_univ_five, reticulated, h0, h1, h2] <;> norm_num

-- The exit probabilities of the leaves `3` and `4` sum to one.
example : visitProb reticulated 0 3 + visitProb reticulated 0 4 = 1 := by
  simp [visitProb_reticulated]
  norm_num

example : b2Index reticulated 0 = 2 - 3 / 4 * logb 2 3 := by
  have hleaves : reticulated.leaves = {3, 4} := by decide
  have hq : logb 2 (1 / 4) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, logb_inv, logb_pow,
      logb_self_eq_one one_lt_two]
    ring
  have h3q : logb 2 (3 / 4) = logb 2 3 - 2 := by
    rw [logb_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow,
      logb_self_eq_one one_lt_two]
    ring
  rw [b2Index, hleaves, sum_pair (by decide), visitProb_reticulated]
  simp only [Matrix.cons_val]
  rw [hq, h3q]
  ring

end DomainsTest.Biology.Phylogenetics.B2Index
