/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-16.9`), CC BY 4.0.
# Computing palindromic length in free groups

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 16.9 (V. G. Bardakov, V. A. Tolstykh,
V. E. Shpilrain).
-/
module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka16Problem9Wanted

universe u

/-- `g` is a palindrome (with respect to the free generators): its reduced word reads the same
backwards. -/
def IsPalindrome {n : ℕ} (g : FreeGroup (Fin n)) : Prop :=
  g.toWord.reverse = g.toWord

/-- The palindromic length of `w`: the least number of palindromes whose product is `w` (finite,
since generators and their inverses are palindromes). -/
noncomputable def palLength {n : ℕ} (w : FreeGroup (Fin n)) : ℕ :=
  sInf {k | ∃ l : List (FreeGroup (Fin n)), l.length = k ∧ (∀ p ∈ l, IsPalindrome p) ∧ l.prod = w}

/-- There is an algorithm computing the palindromic length of an element of `F_n` given as a word:
the function word ↦ palindromic length is computable. -/
def conjecture : Prop :=
  ∀ n : ℕ, Computable fun w : List (Fin n × Bool) => palLength (FreeGroup.mk w)

-- Carried source audit `KOU-16.9` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes, algorithm exists: Diekert-Frid-Natterer-Thumm arXiv:2610.14536 (human) plus
confirmed AI solution. Kourovka Notebook v50 (2 Nov 2026), Problem 16.9 marked solved: see note;
entry status dated 2026-10-20 cites the v48 (6 Oct) revision. This records external mathematics;
no external Lean proof was replayed or imported by this migration. Source: The Kourovka
Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from `OpenConjectures/GroupTheory/Kourovka16Problem9`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka16Problem9Wanted
