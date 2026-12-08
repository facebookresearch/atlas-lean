/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Int.Basic
public import CSLibExt.AutomatedReasoning.StringConstraints.SMTSubstring

@[expose] public section

namespace Cslib.SMTLibSubstringWanted

open Cslib.AutomatedReasoning.SMTLIB.UnicodeStrings

/-- SMT-LIB substring extraction starts at zero-based offset `i` and has length
`min n (w.length - i)` when `0 ≤ i < w.length` and `n > 0`, with the corresponding
prefix/substring/suffix factorization. Otherwise it is empty. Character extraction
`str.at` equals `str.substr` with requested length one and is empty at invalid indices.
Words use all code points from `0x00000` through `0x2FFFF`, and lengths count code
points rather than UTF-8 bytes.

Source: C. Tinelli, C. Barrett and P. Fontaine,
[SMT-LIB Unicode Strings theory](https://smt-lib.org/theories-UnicodeStrings.shtml),
SMT-LIB 2.7, theory revision 2025-12-03, semantic clauses for `str.substr` and `str.at`. -/
public theorem_wanted substring_specification (w : Word) (i n : ℤ) :
    ((0 ≤ i ∧ i < (w.length : ℤ) ∧ 0 < n) →
      ∃ u v t : Word, w = u ++ v ++ t ∧
        (u.length : ℤ) = i ∧
        (v.length : ℤ) = min n ((w.length : ℤ) - i) ∧
        substr w i n = v) ∧
    ((i < 0 ∨ (w.length : ℤ) ≤ i ∨ n ≤ 0) → substr w i n = []) ∧
    strAt w i = substr w i 1 ∧
    ((i < 0 ∨ (w.length : ℤ) ≤ i) → strAt w i = [])

end Cslib.SMTLibSubstringWanted
