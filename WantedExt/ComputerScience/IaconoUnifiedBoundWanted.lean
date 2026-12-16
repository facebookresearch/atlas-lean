/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Dist

/-!
# Iacono's unified bound for binary search tree requests
-/

set_option autoImplicit false

@[expose] public section

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The number of distinct requested keys strictly between two request positions. -/
def distinctKeysBetween {n : ℕ} (requests : List (Fin n))
    (earlier current : Fin requests.length) : ℕ :=
  ((Finset.univ.filter fun i => earlier < i ∧ i < current).image requests.get).card

/-- With `n` keys, the first request contributes `log₂(n + 2)`; the request at a later
position `i` contributes the minimum, over earlier request positions `j`, of
`log₂(w + |x_j − x_i| + 2)`, where `w` is the number of distinct keys requested strictly
between positions `j` and `i` and `|x_j − x_i|` is the distance between the requested keys in
key rank. -/
noncomputable def unifiedAccessCharge {n : ℕ} (requests : List (Fin n))
    (current : Fin requests.length) : ℝ := by
  classical
  exact if h : current.val = 0 then Real.logb 2 ((n + 2 : ℕ) : ℝ) else
    let candidate := fun j : Fin current.val =>
      let earlier : Fin requests.length := ⟨j.val, j.isLt.trans current.isLt⟩
      Real.logb 2
        ((distinctKeysBetween requests earlier current +
          Nat.dist (requests.get earlier).val (requests.get current).val + 2 : ℕ) : ℝ)
    haveI : Nonempty (Fin current.val) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
    (Finset.univ.image candidate).min' (Finset.univ_nonempty.image candidate)

/-- **Iacono's unified bound.** For the finite request list `X` on `[n]`, the value is
the sum over its request positions of `log₂(n + 2)` at the first request and
`min_{t' < t} log₂(w(t', t) + |x_{t'} - x_t| + 2)` thereafter, where `w` counts
distinct keys in the open interval `(t', t)`. The empty list has the empty sum, zero.
As in `Serves`, keys are `Fin n`, representing source key `i.val + 1`; this relabeling
preserves key distances. Request positions are zero-based.

Sources: John Iacono, "Alternatives to Splay Trees with O(log n) Worst-Case Access Times",
SODA (2001); Mihai Bădoiu, Richard Cole, Erik D. Demaine and John Iacono,
"A Unified Access Bound on Comparison-Based Dynamic Dictionaries",
Theoretical Computer Science 382(2) (2007). -/
def_wanted unifiedBound {n : ℕ} (requests : List (Fin n)) :
    {value : ℝ // value = ∑ current : Fin requests.length, unifiedAccessCharge requests current}

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
