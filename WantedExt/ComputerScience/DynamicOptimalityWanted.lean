/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- A BST algorithm chooses an access strategy for every size and initial tree. -/
def Algorithm := ∀ {n : ℕ} (start : Tree n), Strategy start

/-- The least fixed-start offline minimum over all initial trees on the same key set. -/
def IsBestStartOfflineMinimum {n : ℕ} (requests : List (Fin n)) (cost : ℕ) : Prop :=
  IsLeast {c | ∃ start : Tree n, IsOfflineMinimum start requests c} cost

/-- **Dynamic optimality.** The requested predicate holds of a BST algorithm exactly when
one real constant `c > 0`, independent of the key-set size, bounds the normalized cost of
its chosen plan by `c` times the best-start offline minimum, for every initial strict full
BST and every request list of length at least the key-set size. `Tree n` includes `n > 0`,
strict ordering and the full key set; `Fin n` labels the keys `1, …, n` by `i.val + 1`.
The normalized cost and legal pointer operations are those of `Serves`.

Sources: J. Iacono, "In pursuit of the dynamic optimality conjecture", §1, LNCS 8066
(2013), <https://arxiv.org/abs/1306.0207>; D. D. Sleator and R. E. Tarjan,
"Self-adjusting binary search trees", JACM 32(3):652–686 (1985).

The splay-tree conjecture asks whether the splay algorithm satisfies this predicate.
The distinct existence question asks whether some algorithm satisfies it and, for every
fixed initial tree, its strategy satisfies `Online`. Neither question is asserted here;
online prefix dependence is an additional condition, not part of this definition. -/
def_wanted dynamicOptimality :
    { dynamicallyOptimal : Algorithm → Prop //
      ∀ algorithm : Algorithm,
        dynamicallyOptimal algorithm ↔
          ∃ c : ℝ, 0 < c ∧
            ∀ (n : ℕ) (start : Tree n) (requests : List (Fin n)),
              ∀ (hLength : n ≤ requests.length)
                (optCost : ℕ) (hOpt : IsBestStartOfflineMinimum requests optCost),
                ∃ (finish : Tree n) (cost : ℕ),
                  Serves start requests ((algorithm start).plan requests) finish cost ∧
                    (cost : ℝ) ≤ c * (optCost : ℝ) }

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
