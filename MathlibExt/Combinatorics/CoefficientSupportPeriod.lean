/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Notation.Support
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Bounds.Basic

/-! # Spans and periods of coefficient supports -/

@[expose] public section

namespace CoefficientSupport

/-- A natural number `d` is a span of the coefficient sequence `a` if it is positive and
all indices with nonzero coefficient belong to one residue class modulo `d`.

Source: Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge
University Press, 2009, §IV.6.1, Definition IV.5, p. 266,
https://algo.inria.fr/flajolet/Publications/book.pdf. -/
def HasSpan {R : Type*} [Zero R] (a : ℕ → R) (d : ℕ) : Prop :=
  0 < d ∧ ∃ r : ℕ, ∀ n ∈ Function.support a, n ≡ r [MOD d]

/-- A natural number `p` is a period of the coefficient sequence `a` if it is the greatest
positive span of its nonzero coefficient indices.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, §IV.6.1, Definition IV.5, p. 266,
https://algo.inria.fr/flajolet/Publications/book.pdf. -/
def IsPeriod {R : Type*} [Zero R] (a : ℕ → R) (p : ℕ) : Prop :=
  IsGreatest {d | HasSpan a d} p

/-- A coefficient sequence is aperiodic if its greatest span exists and equals one.

Source: Flajolet and Sedgewick, *Analytic Combinatorics*, §IV.6.1, Definition IV.5, p. 266,
https://algo.inria.fr/flajolet/Publications/book.pdf. -/
def IsAperiodic {R : Type*} [Zero R] (a : ℕ → R) : Prop := IsPeriod a 1

/-- Every positive integer is a span of a coefficient sequence with at most one nonzero
index, by the residue-class criterion of Flajolet and Sedgewick, *Analytic Combinatorics*,
§IV.6.1, Definition IV.5, p. 266. -/
theorem hasSpan_of_subsingleton_support {R : Type*} [Zero R] {a : ℕ → R}
    (hs : (Function.support a).Subsingleton) {d : ℕ} (hd : 0 < d) : HasSpan a d := by
  refine ⟨hd, ?_⟩
  by_cases h : (Function.support a).Nonempty
  · obtain ⟨r, hr⟩ := h
    refine ⟨r, fun n hn => ?_⟩
    rw [hs hn hr]
  · exact ⟨0, fun n hn => (h ⟨n, hn⟩).elim⟩

/-- A coefficient sequence with at most one nonzero index has no greatest span: every
positive integer is a span. This is the empty or singleton support case of Flajolet and
Sedgewick, *Analytic Combinatorics*, §IV.6.1, Definition IV.5, p. 266. -/
theorem not_isPeriod_of_subsingleton_support {R : Type*} [Zero R] {a : ℕ → R}
    (hs : (Function.support a).Subsingleton) (p : ℕ) : ¬ IsPeriod a p := by
  intro hp
  exact Nat.not_succ_le_self p (hp.2 (hasSpan_of_subsingleton_support hs (Nat.succ_pos p)))

end CoefficientSupport
