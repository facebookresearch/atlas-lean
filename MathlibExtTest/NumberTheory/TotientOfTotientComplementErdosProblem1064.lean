/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the density of the strict totient-complement inequality

The density theorem implies that the inequality holds for more than half the integers below
all sufficiently large cutoffs. Concrete values also exhibit both strict inequalities and equality.

## References

* T. F. Bloom, Erdős Problems, Problem #1064, https://www.erdosproblems.com/1064.
* F. Luca and C. Pomerance, On some problems of Mąkowski-Schinzel and Erdős concerning the
  arithmetical functions φ and σ, Colloq. Math. (2002), 111-130.
-/

namespace MathlibExtTest.NumberTheory.TotientOfTotientComplementErdosProblem1064

open Filter Finset
open scoped Topology
open MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted

example : ∀ᶠ N : ℕ in atTop,
    (N : ℝ) / 2 < (((range N).filter fun n =>
      Nat.totient (n - Nat.totient n) < Nat.totient n).card : ℝ) := by
  have h := totientExceedsAlmostAll_holds.eventually
    (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [h, eventually_ge_atTop 1] with N hN hpos
  have hN0 : 0 < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hpos)
  unfold totientExceedsProportion at hN
  have H := (lt_div_iff₀ hN0).mp hN
  linarith

example : Nat.totient (14 - Nat.totient 14) < Nat.totient 14 := by
  decide

example : Nat.totient 120 < Nat.totient (120 - Nat.totient 120) := by
  decide

example : Nat.totient (12 - Nat.totient 12) = Nat.totient 12 := by
  decide

end MathlibExtTest.NumberTheory.TotientOfTotientComplementErdosProblem1064
