/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.List.GetD
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Set.Function


/-!
# Cyclic predecessor and successor in suffix-array order

This module defines `varphi` and `varphiInverse` and proves their row actions,
bijection and inverse laws for nonempty texts, and the bounded iteration law
for suffix-array intervals.

Source: Travis Gagie, Gonzalo Navarro, Nicola Prezza, *Fully Functional Suffix Trees
and Optimal Text Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020),
SODA (2018), arXiv:1809.02792.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SuffixArray

/-- The cyclic predecessor in suffix-array order. For a valid text position `i`,
`(suffixArray s).idxOf i` is its inverse suffix-array rank `r`, and `varphi s i` is the text
position of row `r - 1`, or of the last row when `r = 0`.

Gagie, Navarro and Prezza (Section 3, Definition 2) define, for a one-based text `T[1..n]`
ending in a unique least symbol (Section 2), `φ(i) = SA[ISA[i] - 1]` if `ISA[i] > 1` and
`φ(i) = SA[n]` otherwise, so `φ(SA[1]) = SA[n]`. Here positions and ranks are zero-based
natural numbers below `s.length`, and `s` is any list over a linear order, with no terminator.

Source: T. Gagie, G. Navarro and N. Prezza, *Fully Functional Suffix Trees and Optimal Text
Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020), arXiv:1809.02792, Section 3,
Definition 2. -/
def varphi {α : Type*} [LinearOrder α] (s : List α) (i : Nat) : Nat :=
  let r := (suffixArray s).idxOf i
  (suffixArray s).getD (if r = 0 then s.length - 1 else r - 1) 0

/-- The cyclic successor in suffix-array order, the proposed inverse of `varphi` on valid text
positions: for a valid text position `i` of rank `r`, `varphiInverse s i` is the text position of
row `r + 1`, or of the first row when `r` is the last row.

Gagie, Navarro and Prezza, after Definition 2 of Section 3, give `φ⁻¹(SA[p]) = SA[p + 1]` for
the one-based suffix array of a text ending in a unique least symbol; as the inverse of the
permutation `φ`, it sends the last row `SA[n]` to the first row `SA[1]`. Here positions and ranks
are zero-based, and `s` is any list over a linear order.

Source: T. Gagie, G. Navarro and N. Prezza, *Fully Functional Suffix Trees and Optimal Text
Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020), arXiv:1809.02792, Section 3, the
paragraph after Definition 2. -/
def varphiInverse {α : Type*} [LinearOrder α] (s : List α) (i : Nat) : Nat :=
  let r := (suffixArray s).idxOf i
  (suffixArray s).getD (if r + 1 < s.length then r + 1 else 0) 0

/-- **Cyclic predecessor and successor laws in suffix-array order.** For a nonempty text, `varphi`
maps each suffix-array row to the preceding row, wrapping the first row to the last. It
permutes the text positions; its inverse advances one row and wraps the last row
to the first. For `sp ≤ ep < s.length`, its first `ep - sp + 1` iterates from
row `ep` enumerate rows `ep, ep - 1, …, sp`.

The source's one-based positions and ranks are represented here by zero-based
natural numbers below `s.length`. Nonemptiness ensures that the first and last
rows exist; the suffix array contains exactly the nonempty suffixes.

Source: Travis Gagie, Gonzalo Navarro, Nicola Prezza, *Fully Functional Suffix Trees
and Optimal Text Searching in BWT-Runs Bounded Space*, JACM 67(1) (2020),
SODA (2018), arXiv:1809.02792. -/
public theorem varphi_spec {α : Type*} [LinearOrder α] (s : List α)
    (hn : 0 < s.length) :
    Set.BijOn (varphi s) (Set.Iio s.length) (Set.Iio s.length) ∧
    (∀ i : Nat, i < s.length →
      varphiInverse s (varphi s i) = i ∧ varphi s (varphiInverse s i) = i) ∧
    (∀ r : Nat, r < s.length →
      varphi s ((suffixArray s).getD r 0) =
        (suffixArray s).getD (if r = 0 then s.length - 1 else r - 1) 0) ∧
    (∀ r : Nat, r < s.length →
      varphiInverse s ((suffixArray s).getD r 0) =
        (suffixArray s).getD (if r + 1 < s.length then r + 1 else 0) 0) ∧
    (∀ sp ep k : Nat, sp ≤ ep → ep < s.length → k ≤ ep - sp →
      (varphi s)^[k] ((suffixArray s).getD ep 0) =
        (suffixArray s).getD (ep - k) 0)
    := by
  have hrank (r : Nat) (hr : r < s.length) :
      (suffixArray s).idxOf ((suffixArray s).getD r 0) = r := by
    have hr' : r < (suffixArray s).length := by simpa only [suffixArray_length] using hr
    rw [List.getD_eq_getElem _ 0 hr']
    exact (suffixArray_nodup s).idxOf_getElem r hr'
  have hrow (r : Nat) (hr : r < s.length) :
      (suffixArray s).getD r 0 < s.length := by
    have hr' : r < (suffixArray s).length := by simpa only [suffixArray_length] using hr
    rw [List.getD_eq_getElem _ 0 hr']
    exact mem_suffixArray_iff.mp (List.getElem_mem hr')
  have hpred (r : Nat) (hr : r < s.length) :
      varphi s ((suffixArray s).getD r 0) =
        (suffixArray s).getD (if r = 0 then s.length - 1 else r - 1) 0 := by
    simp only [varphi, hrank r hr]
  have hnext (r : Nat) (hr : r < s.length) :
      varphiInverse s ((suffixArray s).getD r 0) =
        (suffixArray s).getD (if r + 1 < s.length then r + 1 else 0) 0 := by
    simp only [varphiInverse, hrank r hr]
  have hpred_lt (r : Nat) (hr : r < s.length) :
      (if r = 0 then s.length - 1 else r - 1) < s.length := by
    split <;> omega
  have hnext_lt (r : Nat) (hr : r < s.length) :
      (if r + 1 < s.length then r + 1 else 0) < s.length := by
    split <;> omega
  have hinv (i : Nat) (hi : i < s.length) :
      varphiInverse s (varphi s i) = i ∧ varphi s (varphiInverse s i) = i := by
    obtain ⟨r, hr, rfl⟩ := exists_getD_suffixArray_eq hi
    constructor
    · rw [hpred r hr, hnext _ (hpred_lt r hr)]
      congr 1
      split_ifs <;> omega
    · rw [hnext r hr]
      by_cases h : r + 1 < s.length
      · rw [ite_eq_left h, hpred _ (by omega), ite_eq_right (by omega)]
        congr 1
      · rw [ite_eq_right h, hpred 0 hn]
        simp only [ite_true]
        congr 1
        omega
  have hmaps : Set.MapsTo (varphi s) (Set.Iio s.length) (Set.Iio s.length) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := exists_getD_suffixArray_eq hi
    rw [hpred r hr]
    exact hrow _ (hpred_lt r hr)
  have hmapsInverse :
      Set.MapsTo (varphiInverse s) (Set.Iio s.length) (Set.Iio s.length) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := exists_getD_suffixArray_eq hi
    rw [hnext r hr]
    exact hrow _ (hnext_lt r hr)
  refine ⟨Set.InvOn.bijOn ⟨fun i hi => (hinv i hi).1, fun i hi => (hinv i hi).2⟩
    hmaps hmapsInverse, hinv, hpred, hnext, ?_⟩
  intro sp ep k hsp hep hk
  induction k generalizing ep with
  | zero => simp only [Function.iterate_zero_apply, Nat.sub_zero]
  | succ k ih =>
      rw [Function.iterate_succ_apply, hpred ep hep, ite_eq_right (by omega)]
      rw [ih (ep - 1) (by omega) (by omega) (by omega)]
      congr 1
      omega

end Cslib.Algorithms.Lean.SuffixArray
