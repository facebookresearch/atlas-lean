/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.EqualizeQueryProbabilities

open StatMech.OSSS Finset
open scoped BigOperators

open StatMech Convexity

-- The averaged revealment formula can compare any two target coordinates directly.
example {E G : Type*} [Fintype E] [Nonempty E] [DecidableEq E] [Group G] [Fintype G]
    (ρ : G →* Equiv.Perm E) (trans : ∀ i j, ∃ g, ρ g i = j) (p : Set.Icc (0 : ℝ) 1)
    (f : ConfigSpace E → Bool) (inv : ∀ g x, f (x ∘ ρ g) = f x)
    (D : StdSimplex ℝ (DecisionTree E)) (ok : ∀ T ∈ D.weights.support, T.Computes f) (i j : E) :
    (𝔼 g, D.weights.sum fun T w => w * reveal (bernoulliWeight p.val) (T.reindex (ρ g)) i) =
      𝔼 g, D.weights.sum fun T w => w * reveal (bernoulliWeight p.val) (T.reindex (ρ g)) j := by
  have eq := (equalize_query_probabilities ρ trans p f inv D ok).2
  exact (eq i).trans (eq j).symm
