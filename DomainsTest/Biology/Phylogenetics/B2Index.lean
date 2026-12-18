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

/-! ### The cherry: a rooted phylogenetic network and a tree -/

-- The cherry is a rooted phylogenetic network with root `none`: the hypotheses of the tree
-- formula are satisfiable.
theorem cherry_isRootedNetwork : IsRootedNetwork cherry none where
  acyclic v h := by
    obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.mp h
    obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.mp h
    exact (cherry_adj b v).mp hb |>.2 ((cherry_adj v c).mp hc).1
  root_no_parent u h := ((cherry_adj u none).mp h).2 rfl
  reachable
    | none => .refl
    | some _ => .single (by simp)

-- Every vertex of the cherry has at most one parent.
theorem cherry_isTree : ∀ v, #{u | cherry.Adj u v} ≤ 1 := by decide

-- The tree formula evaluates on the cherry to `log₂ 2 = 1`, the value of its `B₂` index.
example : b2Index cherry none = 1 := by
  classical
  rw [(b2Index_eq_sum_of_isTree cherry_isRootedNetwork cherry_isTree).2]
  have hint : (univ.filter fun v => ∃ w, cherry.Adj v w) = {none} := by
    ext v
    rcases v with _ | b
    · simpa using ⟨some true, by simp⟩
    · simp
  have hanc : (univ.filter fun u => Relation.TransGen cherry.Adj u none) = ∅ := by
    rw [filter_eq_empty_iff]
    intro u _ h
    obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.mp h
    exact cherry_isRootedNetwork.root_no_parent b hb
  have hcard : #{w | cherry.Adj none w} = 2 := by decide
  rw [hint, sum_singleton, hanc, prod_empty, hcard, Nat.cast_ofNat, logb_self_eq_one one_lt_two,
    one_mul]

-- The same value from the definition.
example : b2Index cherry none = 1 := b2Index_cherry

-- The `B₂` index of the cherry is the Shannon entropy of its exit distribution.
example : b2Index cherry none = InformationTheory.shannonEntropy
    (exitDistribution cherry cherry_isRootedNetwork.acyclic none) :=
  b2Index_eq_shannonEntropy _ _ _

/-! ### Grafting and the root join -/

-- Grafting a cherry at a leaf of a cherry gives the caterpillar with three leaves:
-- `B₂ = 1 + (1 / 2) * 1`.
example : b2Index (graft cherry (some false) cherry none) (.inl none) = 3 / 2 := by
  rw [b2Index_graft cherry_isRootedNetwork.acyclic cherry_isRootedNetwork.acyclic (by simp)
    cherry_isRootedNetwork.root_no_parent, b2Index_cherry, visitProb_cherry]
  norm_num

-- The root join of two cherries is the balanced tree with four leaves: `B₂ = (1 + 1) / 2 + 1`.
example : b2Index (rootJoin cherry none cherry none) (.inl (.inl none)) = 2 := by
  rw [b2Index_rootJoin cherry_isRootedNetwork.acyclic cherry_isRootedNetwork.acyclic
    cherry_isRootedNetwork.root_no_parent cherry_isRootedNetwork.root_no_parent, b2Index_cherry]
  norm_num

/-! ### A network with a reticulation

Root `0` with children `1` and `2`; `1` has children `3` and `4`, and `2` has the single child
`4`, a reticulation. The walk stops at `3` with probability `1 / 4` and at `4` with probability
`1 / 4 + 1 / 2`, and `B₂ = 2 - (3 / 4) log₂ 3`; the tree formula would give `3 / 2`. -/

def reticulated : Digraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
    (i = 2 ∧ j = 4)

instance instDecidableRelReticulatedAdj : DecidableRel reticulated.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
    (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 4)))

theorem reticulated_acyclic : ∀ v, ¬ Relation.TransGen reticulated.Adj v v := by
  have hlt : ∀ u w : Fin 5, reticulated.Adj u w → u < w := by decide
  have key : ∀ {u w : Fin 5}, Relation.TransGen reticulated.Adj u w → u < w := by
    intro u w h
    induction h with
    | single h => exact hlt _ _ h
    | tail _ h ih => exact ih.trans (hlt _ _ h)
  exact fun v h => lt_irrefl v (key h)

theorem visitProb_reticulated :
    visitProb reticulated 0 = ![1, 1 / 2, 1 / 2, 1 / 4, 3 / 4] := by
  funext w
  refine (visitProb_unique reticulated_acyclic _ (fun v => ?_) w).symm
  have h0 : #{x : Fin 5 | x = 1 ∨ x = 2} = 2 := by decide
  have h1 : #{x : Fin 5 | x = 3 ∨ x = 4} = 2 := by decide
  have h2 : #{x : Fin 5 | x = 4} = 1 := by decide
  fin_cases v <;> simp [Fin.sum_univ_five, reticulated, h0, h1, h2] <;> norm_num

-- The exit probabilities of the leaves `3` and `4` sum to one.
example : visitProb reticulated 0 3 + visitProb reticulated 0 4 = 1 := by
  simp [visitProb_reticulated]
  norm_num

example : b2Index reticulated 0 = 2 - 3 / 4 * logb 2 3 := by
  have l0 : ¬ ∀ w, ¬ reticulated.Adj 0 w := by decide
  have l1 : ¬ ∀ w, ¬ reticulated.Adj 1 w := by decide
  have l2 : ¬ ∀ w, ¬ reticulated.Adj 2 w := by decide
  have l3 : ∀ w, ¬ reticulated.Adj 3 w := by decide
  have l4 : ∀ w, ¬ reticulated.Adj 4 w := by decide
  have hq : logb 2 (1 / 4) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, logb_inv, logb_pow,
      logb_self_eq_one one_lt_two]
    ring
  have h3q : logb 2 (3 / 4) = logb 2 3 - 2 := by
    rw [logb_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow,
      logb_self_eq_one one_lt_two]
    ring
  rw [b2Index, sum_filter, Fin.sum_univ_five, ite_eq_right l0, ite_eq_right l1, ite_eq_right l2,
    ite_eq_left l3, ite_eq_left l4, visitProb_reticulated]
  simp only [Matrix.cons_val]
  rw [hq, h3q]
  ring

end DomainsTest.Biology.Phylogenetics.B2Index
