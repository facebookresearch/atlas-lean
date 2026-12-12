/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Find

/-!
# Dynamic optimality for binary search trees

A family of BST strategies has dynamic optimality if one positive real constant bounds
its normalized serving cost on every strict full initial tree on `n > 0` keys and every
finite request list of length at least `n`. The benchmark is the least fixed-start
offline minimum over all initial trees on those keys. We charge one unit per request
in addition to pointer moves and rotations, and do not impose online prefix dependence.

## References

* John Iacono, *In Pursuit of the Dynamic Optimality Conjecture*, in *Space-Efficient Data
  Structures, Streams, and Algorithms*, LNCS 8066, Springer (2013), pp. 236–250, §1.
  The formulation here allows arbitrary initial trees, normalizes the cost, and uses
  the explicit cutoff `n ≤ requests.length` with no additive term.
-/

public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **Dynamic optimality.** Let `A` choose a strategy (a legal plan for every finite request
list) for every initial strict search tree on the full set of `n > 0` keys. The keys are
`Fin n`, with index `i` representing key `i.val + 1`. There must be a single real `c > 0`
such that for every such `n` and initial tree `start`, every request list of length at least
`n`, and every serving run of the plan chosen by `A` from `start`, the normalized cost of the
run is at most `c` times the least offline minimum over all initial trees on the same keys.
Costs count moves and rotations plus one per request, and are cast from `ℕ` to `ℝ` for the
comparison. There is no additive term, no bound on shorter lists, and no online restriction.
See John Iacono, *In Pursuit of the Dynamic Optimality Conjecture* (2013), §1, for the
constant-factor comparison with offline optimal cost. -/
def IsDynamicallyOptimal (A : ∀ n, (start : Tree n) → Strategy start) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ {n} (start : Tree n) (requests : List (Fin n)), n ≤ requests.length →
      ∀ {finish cost opt}, Serves start requests ((A n start).plan requests) finish cost →
        IsLeast {k | ∃ other : Tree n, IsOfflineMinimum other requests k} opt →
        (cost : ℝ) ≤ c * (opt : ℝ)

/-- **Dynamic optimality via fixed-start offline minima.** A family `A` of strategies on
all strict full initial trees on `n > 0` keys is dynamically optimal if and only if one
real `c > 0` bounds its normalized serving cost by `c` times the offline minimum from
*every* independently chosen initial tree on the same keys. The comparison holds for
every algorithm initial tree, every finite request list of length at least `n`, and
every serving run of the strategy's chosen plan. The natural costs are cast to `ℝ`.
The minimum over offline initial trees is attained because there is a fixed-start
offline minimum and costs are natural numbers. -/
theorem isDynamicallyOptimal_iff_forall_offlineMinimum
    {A : ∀ n, (start : Tree n) → Strategy start} :
    IsDynamicallyOptimal A ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ {n} (start : Tree n) (requests : List (Fin n)), n ≤ requests.length →
          ∀ {finish cost}, Serves start requests ((A n start).plan requests) finish cost →
            ∀ {other : Tree n} {opt}, IsOfflineMinimum other requests opt →
              (cost : ℝ) ≤ c * (opt : ℝ) := by
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c, hc, ?_⟩
    intro n start requests hlen finish cost hrun other opt hopt
    classical
    have hex : ∃ k, ∃ t : Tree n, IsOfflineMinimum t requests k := by
      obtain ⟨k, hk⟩ := exists_offlineMinimum start requests
      exact ⟨k, start, hk⟩
    have hbest : IsLeast {k | ∃ t : Tree n, IsOfflineMinimum t requests k} (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun _ hk => Nat.find_min' hex hk⟩
    have hle : (Nat.find hex : ℝ) ≤ (opt : ℝ) := Nat.cast_le.mpr (hbest.2 ⟨other, hopt⟩)
    exact (hbound start requests hlen hrun hbest).trans (mul_le_mul_of_nonneg_left hle hc.le)
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c, hc, ?_⟩
    intro n start requests hlen finish cost opt hrun hopt
    obtain ⟨other, hother⟩ := hopt.1
    exact hbound start requests hlen hrun hother

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
