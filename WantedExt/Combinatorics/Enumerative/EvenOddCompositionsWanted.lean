/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.Enumerative.EvenOddCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedResiduePartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedLargePartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedMinimumPartCompositions
public import MathlibExt.Combinatorics.Enumerative.SignedResidueClassCompositions
public import MathlibExt.Combinatorics.Enumerative.Partition.FranklinPartitionIdentity
public import MathlibExt.Combinatorics.Enumerative.Partition.NyirendaDistinctPartsModFour
public import MathlibExt.Combinatorics.Enumerative.Partition.LegendreDistinctParts
public import MathlibExt.Combinatorics.Enumerative.SignedResidueClassLargePartCompositions

namespace MetaMathlibExt

@[expose] public section

/-! A composition or partition is even (odd) if its number of parts is even
(odd). Compositions are Mathlib's `Composition`, partitions are
`Nat.Partition`, and partitions into distinct parts are
`Nat.Partition.distincts`. -/

/-- **Nyirenda's identity for distinct parts modulo an odd number.** Let $r \ge 1$ and $n$ be
natural numbers, and let $E(n)$ and $O(n)$ be the numbers of partitions of $n$ into distinct
parts, each congruent to $0$, $r$ or $r + 1$ modulo $2r + 1$, with an even and an odd number of
parts, respectively. If $2n = j((2r + 1)j + 1)$ or $2n = j((2r + 1)j - 1)$ for some integer
$j \ge 0$, then $E(n) - O(n) = (-1)^j$; otherwise $E(n) - O(n) = 0$.

Source: Jia Huang, *Even and Odd Compositions with Restricted Parts*, Journal
of Integer Sequences 27 (2024), Article 24.6.5, Theorem 9 (Nyirenda)
(`jis-2024-24.6.5-thm-9`). -/
public theorem_wanted sum_distincts_mod_two_mul_add_one_neg_one_pow_card (r n : ℕ)
    (hr : 1 ≤ r) :
    (∀ j : ℕ, 2 * n = j * ((2 * r + 1) * j + 1) ∨ 2 * n = j * ((2 * r + 1) * j - 1) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (2 * r + 1) = 0 ∨ a % (2 * r + 1) = r ∨ a % (2 * r + 1) = r + 1),
          (-1 : ℤ) ^ p.parts.card = (-1) ^ j) ∧
      ((∀ j : ℕ, 2 * n ≠ j * ((2 * r + 1) * j + 1) ∧ 2 * n ≠ j * ((2 * r + 1) * j - 1)) →
        ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts,
            a % (2 * r + 1) = 0 ∨ a % (2 * r + 1) = r ∨ a % (2 * r + 1) = r + 1),
          (-1 : ℤ) ^ p.parts.card = 0)

end

end MetaMathlibExt
