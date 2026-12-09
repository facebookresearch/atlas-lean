/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sort.Audit

/-!
# Sorting and selection audit checks

The audit module states no declarations of its own. These checks import only the audit module
and pin the statements its documentation cites, with the hypotheses and constants it gives, so
the summary stops building if one of them changes.
-/

namespace Cslib.Algorithms.Lean.TimeM

universe u

example {α : Type} [LinearOrder α] (xs : List α) :
    List.Pairwise (· ≤ ·) ⟪mergeSort xs⟫ ∧ List.Perm ⟪mergeSort xs⟫ xs :=
  mergeSort_correct xs

example {α : Type} [LinearOrder α] (xs : List α) :
    (mergeSort xs).time ≤ xs.length * Nat.clog 2 xs.length :=
  mergeSort_time xs

example {α : Type u} {k : Nat} (key : α → Fin k) (input : Array α) :
    List.Pairwise (fun x y => key x ≤ key y) (countingSort key input).ret.toList ∧
      List.Perm (countingSort key input).ret.toList input.toList ∧
      ∀ q : Fin k,
        (countingSort key input).ret.toList.filter (fun x => key x == q) =
          input.toList.filter fun x => key x == q :=
  countingSort_correct key input

example {α : Type u} {k : Nat} (key : α → Fin k) (input : Array α) :
    (countingSort key input).time ≤ 7 * input.size + 3 * k :=
  countingSort_time key input

example {α : Type u} {b d : Nat} (digits : α → _root_.Vector (Fin b) d) (input : Array α)
    (hb : 2 ≤ b) :
    List.Pairwise (fun x y => digits x ≤ digits y) (radixSort digits input hb).ret.toList ∧
      List.Perm (radixSort digits input hb).ret.toList input.toList ∧
      (∀ v : _root_.Vector (Fin b) d,
        (radixSort digits input hb).ret.toList.filter (fun x => digits x == v) =
          input.toList.filter fun x => digits x == v) ∧
      List.Pairwise
        (fun x y =>
          Nat.ofDigits b ((digits x).toList.reverse.map Fin.val) ≤
            Nat.ofDigits b ((digits y).toList.reverse.map Fin.val))
        (radixSort digits input hb).ret.toList :=
  radixSort_correct digits input hb

example {α : Type u} {b d : Nat} (digits : α → _root_.Vector (Fin b) d) (input : Array α)
    (hb : 2 ≤ b) :
    (radixSort digits input hb).time ≤ d * (7 * input.size + 3 * b) :=
  radixSort_time digits input hb

example {α : Type u} [LinearOrder α] {xs : List α} {k : Nat} {x : α}
    (hresult : (medianOfMedians xs k).ret = some x) :
    x ∈ xs ∧ xs.countP (fun y => decide (y < x)) ≤ k ∧
      k < xs.countP (fun y => decide (y ≤ x)) :=
  medianOfMedians_correct hresult

example {α : Type u} [LinearOrder α] (xs : List α) (k : Nat) (hk : k < xs.length) :
    ∃ x, (medianOfMedians xs k).ret = some x :=
  medianOfMedians_exists xs k hk

example {α : Type u} [LinearOrder α] (xs : List α) (k : Nat) :
    (medianOfMedians xs k).time ≤ 80 * xs.length :=
  medianOfMedians_time xs k

end Cslib.Algorithms.Lean.TimeM

example (n : Nat) : Nat.clog 2 (Nat.factorial n) ≤ n * Nat.clog 2 n :=
  Cslib.Query.clog_factorial_le_mul_clog n

example {α : Type} [Infinite α] (n : Nat) :
    ∃ xs : List α, xs.length ≤ n ∧ ∃ oracle : {ι : Type} → Cslib.Query.LEQuery α ι → ι,
      Nat.clog 2 (Nat.factorial n) ≤ (Cslib.Query.mergeSort xs).countQueries oracle :=
  Cslib.Query.mergeSort_lowerBound n
