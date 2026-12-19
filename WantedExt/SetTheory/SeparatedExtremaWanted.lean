/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace MathlibExt.SetTheory.SeparatedExtremaWanted

/-- **Supremum and infimum of separated real sets.**
If `A` and `B` are nonempty sets of real numbers with `a ≤ b` for every `a ∈ A` and `b ∈ B`,
then `A` is bounded above, `B` is bounded below, and `sSup A ≤ sInf B`.

Source: J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I*, version 6.3,
https://www.jirka.org/ra/, §1.2, Proposition 1.2.7, p. 33. -/
public theorem_wanted bddAbove_bddBelow_and_sSup_le_sInf {A B : Set ℝ} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) :
    BddAbove A ∧ BddBelow B ∧ sSup A ≤ sInf B

end MathlibExt.SetTheory.SeparatedExtremaWanted
