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
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Nat.Dist

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The number of distinct keys strictly after the latest occurrence of `key` in the
preceding request history, or the universe size `n` if there is no such occurrence. -/
def workingSetNumber {n : ℕ} (history : List (Fin n)) (key : Fin n) : ℕ :=
  if key ∈ history then
    (history.reverse.takeWhile (fun x => x != key)).dedup.length
  else n

/-- **Dynamic finger and working-set bounds.** For a finite request sequence
`X = (x₁, …, xₘ)` on the `n` keys, the first component is
`DF(X) = ∑ t = 2, …, m, log₂(|xₜ - xₜ₋₁| + 2)` and the second is
`WS(X) = ∑ t = 1, …, m, log₂(ωₜ + 2)`. Here `ωₜ` counts distinct keys strictly
between the latest previous occurrence of `xₜ` and the current request, or equals `n`
if there is no previous occurrence. Both logarithms are real-valued.
Keys of `Fin n` represent `1, …, n` by `key.val + 1`, preserving distances.
These are sequence-bound definitions; they assert no execution-cost guarantee for `Serves`.

Sources: Richard Cole, *On the Dynamic Finger Conjecture for Splay Trees. Part II:
The Proof*, SIAM Journal on Computing 30(1), 2000; Daniel D. Sleator and Robert E. Tarjan,
*Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), 1985. -/
def_wanted dynamicFingerWorkingSetBounds (n : ℕ) :
    { bounds : List (Fin n) → ℝ × ℝ // ∀ requests : List (Fin n),
      (bounds requests).1 =
        ((requests.zip requests.tail).map fun pair =>
          Real.logb 2 ((Nat.dist pair.2.val pair.1.val : ℝ) + 2)).sum ∧
      (bounds requests).2 =
        (requests.zipIdx.map fun entry =>
          Real.logb 2 ((workingSetNumber (requests.take entry.2) entry.1 : ℝ) + 2)).sum }

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
