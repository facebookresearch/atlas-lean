/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/108.lean` (google-deepmind/formal-conjectures, commit
d16e05aded22b8c467a0a27c14b2311f53185006):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# OEIS A000108
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA000108Wanted

/-! Source record `FC-OeisA000108`, ported from FormalConjectures
`OEIS/108.lean` and checked against oeis.org/A000108. Fractional parts of
sums of Catalan-number reciprocals; `catalan` and `Int.fract` are
Mathlib's (`catalan n = Nat.centralBinom n / (n + 1)` by
`catalan_eq_centralBinom_div`). Test evaluations omitted (proofs live
upstream). Status: resolved true (formal proof upstream). -/

/-- Reciprocals of Catalan numbers. -/
def aRat (n : ℕ) : ℚ := (catalan n : ℚ)⁻¹

/-- Sums of Catalan-number reciprocals. -/
def catalanReciprocalSum (j k : ℕ) : ℚ :=
  (Finset.Icc j k).sum aRat

/-- The index condition on `(j, k)`. -/
def IndexCond (j k : ℕ) : Prop :=
  1 ≤ k ∧ min 2 k ≤ j ∧ j ≤ k

/-- The fractional part of a rational number. -/
def fracPart (q : ℚ) : ℚ := Int.fract q

/-- Distinct index pairs give distinct fractional parts. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def catalanReciprocalSum_fracPart_inj : Prop :=
  ∀ ⦃j₁ k₁ j₂ k₂ : ℕ⦄,
    IndexCond j₁ k₁ → IndexCond j₂ k₂ →
    (j₁, k₁) ≠ (j₂, k₂) →
    fracPart (catalanReciprocalSum j₁ k₁) ≠
      fracPart (catalanReciprocalSum j₂ k₂)

/--
Resolved true: The OEIS conjecture (Z.-W. Sun, 2015): 'All the rational numbers Sum_{i=j..k}
1/a(i) with 0 < min{2,k} <= j <= k have pairwise distinct fractional parts'. It matches
IndexCond (1 <= k, min 2 k <= j <= k). formal-conjectures tags it research solved, with a public
formal proof found by the arXiv:2605.22763 methods. A short elementary proof also checks out:
C_{i+1}/C_i >= 5/2 for i >= 2, so the tail after j sums to at most (2/3)/C_j. Hence every sum
with j >= 2 is < 1 and equals its fractional part, sums are injective in (j,k), and (1,1) gives
fractional part 0 while every other sum is positive. The OEIS page still says 'Conjecture'. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: OEIS A000108, comment by Zhi-Wei Sun (24 Sep 2015), https://oeis.org/A000108;
formal-conjectures OEIS/108.lean, catalanReciprocalSum_fracPart_inj,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/108.lean;
public WIP formal proof (fork),
https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/108.wip.lean#L255;
G. Tsoukalas et al., Advancing Mathematics Research with AI-Driven Formal Proof Search,
arXiv:2605.22763v2, https://arxiv.org/abs/2605.22763. Moved from
`OpenConjectures/NumberTheory/OeisA000108`.
-/
public theorem_wanted catalanReciprocalSum_fracPart_inj_holds : catalanReciprocalSum_fracPart_inj

end MathlibExt.NumberTheory.OeisA000108Wanted
