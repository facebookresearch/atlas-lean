/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PromiseApproximationSearch
import Mathlib.Tactic

namespace PromiseApproximationSearchTest
open Complexity.PromiseApproximationSearch Finset

-- Estimates 3 and 6 are both valid for a hidden target 6 at approximation factor 2.
-- Thresholds 4,5,6 split the coins evenly; a promise solver may be false,true,false there.
private def A (r : Bool) := if r then 3 else 6
private def Q (k : ℕ) := decide (k ≤ 3 ∨ k = 5)
example : Resolves A Q := by
  intro k
  by_cases hk : k ≤ 6
  · interval_cases k <;> decide
  · have hA : ∀ r, ¬ k ≤ A r := by intro r; cases r <;> unfold A <;> simp <;> omega
    have e : (univ.filter fun r : Bool ↦ k ≤ A r) = ∅ := filter_false_of_mem (fun r _ ↦ hA r)
    dsimp only
    rw [e]; norm_num [Q,show ¬ k ≤ 3 by omega,show k ≠ 5 by omega]

example : Q 4 = false ∧ Q 5 = true ∧ bisect Q 3 0 8 = (3,3) := by decide

-- Zero comes back even if the public upper bound is positive. No sentinel evaluation
-- is charged, and adjacent sentinels cost zero even when the supplied fuel is positive.
example : bisect (fun _ ↦ false) 4 0 11 = (0,3) ∧ bisect Q 10 3 4 = (3,0) := by decide

-- The first factor-one comparison can be chosen adaptively, but eight possible exact
-- targets still require three bits of comparison output in the worst case.
example (t : Comparisons) (hc : ∀ v ≤ 7, read v t = v) : 3 ≤ depth t := exact_depth 7 t hc

end PromiseApproximationSearchTest
