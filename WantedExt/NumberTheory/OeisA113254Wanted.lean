/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OEIS A113254
-/
module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA113254Wanted

/-! Source record `FC-OeisA113254`, ported from FormalConjectures
`OEIS/113254.lean` and checked against oeis.org/A113254. Fourth-order
recurrence (`m = 8` family member); odd-indexed terms are perfect
squares. Test evaluations omitted (proofs live upstream). Status:
claimed to hold (unrefereed) (formal proof referenced upstream). -/

/-- The recurrence with initial values `-1, 4, 176, 3136`. -/
def a (n : ℕ) : ℤ :=
  match n with
  | 0 => -1
  | 1 => 4
  | 2 => 176
  | 3 => 3136
  | n' + 4 => -4 * a (n' + 3) + 256 * a (n' + 1) + 4096 * a n'

/-- Odd-indexed terms are perfect squares. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def a_odd_is_square : Prop :=
  ∀ n : ℕ, IsSquare (a (2 * n + 1))

/--
Claimed to hold (unrefereed): An independent recurrence argument verifies the identity. The characteristic
polynomial x^4+4x^3-256x-4096 factors as (x-8)(x+8)(x^2+4x+64), with roots 8, -8, rho, conj(rho)
where rho = -2+2 sqrt(15) i. Let Y(0)=2, Y(1)=56, Y(n) = -4Y(n-1) - 64Y(n-2). Both a(2n+1) and
Y(n)^2 lie in the span of 64^n, rho^{2n} and conj(rho)^{2n}, three distinct values, so they
satisfy the same 3rd-order recurrence and agree at n=0,1,2 (4, 3136, 123904). Hence a(2n+1) =
Y(n)^2 for all n. A Python check confirmed the identity for n=0..37. OEIS records an AI-found
Lean proof by the same route. This records external mathematics; no external Lean proof was
replayed or imported by this migration. Source: OEIS A113254, https://oeis.org/A113254; formal
proof linked from formal-conjectures OEIS/113254.lean; see also arXiv:2605.22763,
https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/113254.wip.lean#L130.
Moved from `OpenConjectures/NumberTheory/OeisA113254`.
-/
public theorem_wanted a_odd_is_square_holds : a_odd_is_square

end MathlibExt.NumberTheory.OeisA113254Wanted
