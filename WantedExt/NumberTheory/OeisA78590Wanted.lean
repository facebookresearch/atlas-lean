/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/78590.lean` (google-deepmind/formal-conjectures, commit
1bb238f2be65a7d796fb29a15f1c89f764062515):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# OEIS A078590
-/
module

public import Mathlib.Data.Nat.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA78590Wanted

/-! Source record `FC-OeisA78590`, ported from FormalConjectures
`OEIS/78590.lean` and checked against oeis.org/A078590. The Somos-like
recurrence is not always integral (first failure at `n = 7`), so the
negative answer is elaborated to the negation. Core Lean only.
Test evaluations omitted (proofs live upstream). Status: resolved true
(formal proof referenced upstream). -/

/-- `a(1) = a(2) = 1`, `a(n) = (2^a(n-1)+1)/a(n-2)`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => (2 ^ a (n + 2) + 1) / a (n + 1)

/-- The divisibility does not always hold. -/
def conjecture : Prop :=
  ¬ ∀ (n : ℕ), 3 ≤ n → a (n - 2) ∣ 2 ^ a (n - 1) + 1

/--
Resolved true: The OEIS question 'Are all terms integers?' (data lists a(1..6) only) has answer
no: a(5) = 171 does not divide 2^a(6) + 1. Direct computation gives 2^a(6) + 1 ≡ 9 (mod 171),
divisible by 9 but not by 19. The Lean target is the negation ('not for all n >= 3, a(n-2) |
2^a(n-1) + 1'), witnessed at n = 7, so polarity is right: the target holds. A public sorry-free
Lean proof (seventh_step_fails) exists, and formal-conjectures tags it research solved. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: OEIS A078590 (B. Cloitre, 2002), https://oeis.org/A078590; public Lean proof, theorems
seventh_step_fails and current_formal_conjectures_target_false,
https://github.com/KitaKen1/oeis-a078590-counterexample/blob/3bdf1cee8e7e4cbc4fe83354e4be8ca1eee46de3/lean/OeisA78590CounterexampleFC.lean#L55-L61;
formal-conjectures OEIS/78590.lean,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/78590.lean.
Moved from `OpenConjectures/NumberTheory/OeisA78590`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.OeisA78590Wanted
