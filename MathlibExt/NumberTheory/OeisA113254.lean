/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The auxiliary sequence and recurrence proof are adapted from:
Repository: https://github.com/mo271/formal-conjectures
Revision: a32396489dcb8f86c3549b93aa358ac6a10a3a1f
Path: FormalConjectures/OEIS/113254.wip.lean
Copyright 2026 The Formal Conjectures Authors.
License: Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# OEIS A113254

Defines the fourth-order integer recurrence `a` and proves `a_odd_is_square_holds`:
every odd-indexed term is a square. An auxiliary second-order recurrence has squares
satisfying the same third-order recurrence as the odd-indexed terms of `a`.

Source: OEIS A113254, https://oeis.org/A113254, which defines the sequence as the case m = 8 of a
family of recurrences and records the conjecture that the odd-indexed terms of every member of the
family are squares (see A113249). The auxiliary sequence and recurrence proof are adapted from a
Lean proof in FormalConjectures/OEIS/113254.wip.lean of a fork of formal-conjectures,
https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/113254.wip.lean#L130.
The proof was found by the AlphaProof Nexus agent (arXiv:2605.22763); its output is
APNOutputs/OEIS/oeis_113254_conjecture_0.lean in google-deepmind/alphaproof-nexus-results at commit
42f344cfa9d57154f36e6b9bef1f71760a438c54.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA113254Wanted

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

private def rootSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 56
  | n + 2 => -4 * rootSeq (n + 1) - 64 * rootSeq n

private theorem rootSeqSqRec (n : ℕ) :
    rootSeq (n + 3) ^ 2 = -48 * rootSeq (n + 2) ^ 2 +
      3072 * rootSeq (n + 1) ^ 2 + 262144 * rootSeq n ^ 2 := by
  have h2 : rootSeq (n + 2) = -4 * rootSeq (n + 1) - 64 * rootSeq n := rfl
  have h3 : rootSeq (n + 3) = -4 * rootSeq (n + 2) - 64 * rootSeq (n + 1) := rfl
  rw [h3, h2]
  ring

private theorem aStepSix (k : ℕ) :
    a (k + 6) = -48 * a (k + 4) + 3072 * a (k + 2) + 262144 * a k := by
  have h0 : a (k + 4) = -4 * a (k + 3) + 256 * a (k + 1) + 4096 * a k := rfl
  have h1 : a (k + 5) = -4 * a (k + 4) + 256 * a (k + 2) + 4096 * a (k + 1) := rfl
  have h2 : a (k + 6) = -4 * a (k + 5) + 256 * a (k + 3) + 4096 * a (k + 2) := rfl
  linarith only [h0, h1, h2]

private theorem aEqRootSeqSq (n : ℕ) :
    a (2 * n + 1) = rootSeq n ^ 2 ∧
      a (2 * n + 3) = rootSeq (n + 1) ^ 2 ∧
      a (2 * n + 5) = rootSeq (n + 2) ^ 2 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [Nat.mul_succ, Nat.add_assoc]
    refine ⟨ih.2.1, ih.2.2, ?_⟩
    have ha := aStepSix (2 * n + 1)
    simp only [Nat.add_assoc] at ha
    rw [ih.1, ih.2.1, ih.2.2] at ha
    exact ha.trans (rootSeqSqRec n).symm

/--
With $m = 8$, let $a(0) = -1$, $a(1) = 4$, $a(2) = -13 + 6(m-1) + 3(m-1)^2 = 176$,
$a(3) = (m^2-8)^2 = 3136$ and
$a(n) = m^4 a(n-4) + (2m)^2 a(n-3) - 4a(n-1) = 4096\,a(n-4) + 256\,a(n-3) - 4a(n-1)$ ($n \ge 4$).
Then $a(2n+1)$ is a perfect square for every $n \ge 0$.

Source: OEIS A113254, https://oeis.org/A113254, which defines the sequence as the case $m = 8$ of a
family of recurrences and records the conjecture that $a(2n+1)$ is a perfect square for every member
of the family (see A113249).
-/
public theorem a_odd_is_square_holds : a_odd_is_square := by
  intro n
  rw [(aEqRootSeqSq n).1]
  exact IsSquare.sq (rootSeq n)

end MathlibExt.NumberTheory.OeisA113254Wanted
