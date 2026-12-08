/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.KMerger
public import Mathlib.Data.List.Sort

namespace Cslib.Algorithms.Lean.KMerger

/-- **Successive batches of a k-merger.** For height `h`, let `k = arity h = 2^(2^h)`.
Starting with empty internal buffers and `k` nondecreasing finite input streams, after
`n` invocations the next invocation returns the next `k³` records of their sorted merge,
with multiplicities preserved. If fewer records remain, it returns all of them.

The device is the existing `invoke`: at `k = 2` it merges directly; at height `h + 1`,
its `arity h` persistent left children feed circular buffers of capacity `2 * batch h`
and one persistent right child. Each invocation makes `batch h` right-child calls,
refilling each buffer strictly below `batch h` by one left-child call before each.
Here `arity h = √k` and `batch h = k^(3/2)` for the parent. The existing `words`,
`leftBase`, `ringBase` and `rightBase` give the recursive contiguous buffer layout.
Both internal state and residual external streams are retained between calls.
Only the supported arities are specified; no rounding or padding convention is assumed.

Source: M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran,
*Cache-oblivious algorithms*, Proceedings of the 40th Annual Symposium on Foundations
of Computer Science, 1999, §4, the k-merger invariant and Figure 3. -/
theorem_wanted invoke_eq_take_drop_mergeSort {α : Type*} [LinearOrder α]
    (h n : ℕ) (inputs : Streams α (arity h))
    (hSorted : ∀ i, (inputs i).Pairwise (· ≤ ·)) :
    let prior := repeatCalls (invoke h) n (empty α h) inputs
    (invoke h prior.2.1 prior.2.2).1 =
      (((List.ofFn inputs).flatten.mergeSort (fun a b => decide (a ≤ b))).drop
        (n * batch h)).take (batch h)

end Cslib.Algorithms.Lean.KMerger
