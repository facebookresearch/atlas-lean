/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SuffixArray
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Logic.Function.Iterate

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
theorem_wanted varphi_spec {α : Type*} [LinearOrder α] (s : List α)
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

end Cslib.Algorithms.Lean.SuffixArray
