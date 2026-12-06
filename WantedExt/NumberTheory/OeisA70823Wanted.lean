/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OEIS A070823
-/
module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA70823Wanted

/-! Source record `FC-OeisA70823`, ported from FormalConjectures
`OEIS/70823.lean` and checked against oeis.org/A070823. Concatenation
recurrence; the `2^j·3^k·s` form is false (counterexample at `a(20)`),
so the negative answer is elaborated to the negation. Test
evaluations omitted (proofs live upstream). Status: resolved true
(formal proof referenced upstream). -/

/-- Digits of `n` base 10 (1 digit for 0). -/
def numDigitsBase10 (n : ℕ) : ℕ :=
  if n = 0 then 1 else Nat.log 10 n + 1

/-- Concatenate `x` followed by `y` base 10. -/
def concatenate (x y : ℕ) : ℕ :=
  x * 10 ^ (numDigitsBase10 y) + y

/-- The concatenation recurrence. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 =>
    let cat1 := concatenate (a (n + 2)) (a (n + 1))
    let cat2 := concatenate (a (n + 1)) (a (n + 2))
    ((cat1 : ℤ) - (cat2 : ℤ)).natAbs

/-- Terms past `a(2)` are not all `2^j·3^k` times a squarefree. -/
def conjecture : Prop :=
  ¬ ∀ (n : ℕ), 2 < n →
    a n ≡ 0 [MOD 3] ∧
      ∃ j k s : ℕ, a n = 2 ^ j * 3 ^ k * s ∧ Squarefree s

/--
Resolved true: Independent exact-integer computation verifies this counterexample. With the Lean
definition (a 0 = a 1 = 0, a 2 = 1, natAbs of the difference of the two decimal concatenations),
a(20) has 3869 digits and is divisible by 13^2 but not 13^3. So a(20) = 2^j 3^k s forces 13^2 |
s, s is not squarefree, and the universally quantified claim fails at n=20. The target is
already the negation 'not forall n>2, ...', so its polarity is holds, consistent with
resolved_true. The Lean indices equal OEIS offset-1 indices: a(3)=9, a(4)=72, a(5)=243 and a(12)
all match OEIS. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: OEIS A070823, https://oeis.org/A070823; formal-conjectures
OEIS/70823.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/70823.lean.
Moved from `OpenConjectures/NumberTheory/OeisA70823`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.OeisA70823Wanted
