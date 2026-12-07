/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Greedy.KMerger

public section

namespace Cslib.Algorithms.Lean.KMerger

/-- Every intermediate FIFO in the recursive state respects its double-child-batch capacity. -/
def buffersFit (α : Type*) : (h : ℕ) → State α h → Prop
  | 0, _ => True
  | h + 1, layer =>
    (∀ i, (layer.rings i).ready.length ≤ 2 * batch h) ∧
    (∀ i, buffersFit α h (layer.left i)) ∧ buffersFit α h layer.right

/-- **The recursive k-merger (funnel).** The existing cache-independent machine of height `h`
has `k = 2^(2^h)` inputs and emits the next `k³` records on each invocation. Successive calls
thread both the returned state and residual streams from the empty initialization. Inputs are
already sorted; repeated keys are retained. For finite streams, the last batch consists of all
remaining records, and subsequent batches are empty.

At height `h + 1`, `s = arity h` satisfies `s² = k`, and `q = batch h = s³` is the integer
`k^(3/2)`. There are `s` left children on disjoint groups of `s` inputs, one right child, and
`s` FIFO buffers of capacity `2q`. Each of the `q` steps refills every buffer below `q` by one
left invocation before one right invocation. An exhausted child may supply fewer than `q`
records. The packed intervals cover the parent's intermediate record storage in order, so
children and buffers occupy disjoint contiguous blocks; the same clause applies recursively
at every height. Ring addresses remain inside their allocated blocks.

Sources: Frigo, Leiserson, Prokop and Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999,
§4 and Figure 3; ACM Transactions on Algorithms 8(1), 2012. Prokop, *Cache-Oblivious Algorithms*,
Master's thesis, Massachusetts Institute of Technology, 1999. -/
theorem_wanted invoke_spec (α : Type*) [LinearOrder α] (h : ℕ) :
    arity h = 2 ^ (2 ^ h) ∧
    batch h = arity h ^ 3 ∧
    (∀ (inputs : Streams α (arity h)),
      (∀ i, (inputs i).Pairwise (fun a b => a ≤ b)) → ∀ n : ℕ,
        let prior := repeatCalls (invoke h) n (empty α h) inputs
        let result := invoke h prior.2.1 prior.2.2
        let merged := (List.ofFn inputs).flatten.mergeSort (fun a b => decide (a ≤ b))
        result.1 = (merged.drop (n * batch h)).take (batch h) ∧
        result.1.length = min (batch h) (merged.length - n * batch h) ∧
        buffersFit α h prior.2.1 ∧ buffersFit α h result.2.1) ∧
    (arity 0 = 2 ∧ ∀ (st : State α 0) (inputs : Streams α 2),
      invoke 0 st inputs =
        let (xs, left, right) := binary 8 (inputs (0 : Fin 2)) (inputs (1 : Fin 2))
        (xs, PUnit.unit, fun i => if i.val = 0 then left else right)) ∧
    (State α (h + 1) = Layer α (State α h) (arity h) ∧
      arity (h + 1) = arity h * arity h ∧
      batch h * batch h = batch (h + 1) ∧
      invoke (α := α) (h + 1) = repeatCalls (step (batch h) (invoke h)) (batch h) ∧
      (∀ (layer : Layer α (State α h) (arity h))
        (inputs : Streams α (arity h * arity h)),
        step (batch h) (invoke h) layer inputs =
          let cells := Vector.ofFn fun i =>
            supply (batch h) (invoke h) (layer.left i) (layer.rings i)
              (fun j => inputs (finProdFinEquiv (i, j)))
          let (xs, right, suffixes) := invoke h layer.right (fun i => (cells.get i).1.ready)
          let rings := Vector.ofFn fun i => (cells.get i).1.afterRead (batch h) (suffixes i)
          let next := ⟨fun i => (cells.get i).2.1, rings.get, right⟩
          let tails := Vector.ofFn fun ij : Fin (arity h * arity h) =>
            (cells.get ij.divNat).2.2 ij.modNat
          (xs, next, tails.get)) ∧
      (∀ (left : State α h) (ring : Buffer α) (inputs : Streams α (arity h)),
        supply (batch h) (invoke h) left ring inputs =
          (if ring.ready.length < batch h then
            let (xs, left', rest) := invoke h left inputs
            (⟨ring.head, ring.ready ++ xs⟩, left', rest)
          else (ring, left, inputs)) ∧
        (ring.ready.length ≤ 2 * batch h →
          (supply (batch h) (invoke h) left ring inputs).1.ready.length ≤ 2 * batch h)) ∧
      (∀ base : ℕ,
        ((List.ofFn fun i : Fin (arity h) => List.range' (leftBase h base i) (words h)) ++
          (List.ofFn fun i : Fin (arity h) =>
            List.range' (ringBase h base i) (2 * batch h)) ++
          [List.range' (rightBase h base) (words h)]).flatten =
            List.range' base (words (h + 1))) ∧
      (∀ (ring : Buffer α) (base j : ℕ),
        base ≤ ring.address (batch h) base j ∧
        ring.address (batch h) base j < base + 2 * batch h))

end Cslib.Algorithms.Lean.KMerger
