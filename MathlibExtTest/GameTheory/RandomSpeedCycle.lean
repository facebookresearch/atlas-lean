/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.RandomSpeedCycle
import Mathlib.Tactic

/-!
**A cyclic wrap and a nonconstant opposing sequence.**
On five sites a speed of three quarters with phase four fifths wraps the token between
times one and two. The uniform guarantee also applies to the prescribed sequence
$2t\bmod 5$, although that token need not advance to a neighboring site.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), §3.3.2, Proposition 3.3.2, pp. 64–65, for the random-speed game.
The particular wrapped path, opposing sequence and bound with $50$ are checked here. -/

namespace MathlibExtTest.GameTheory.RandomSpeedCycle

open MathlibExt.GameTheory.RandomSpeedCycle

example : site 5 1 (3/4, 4/5) = 4 ∧ site 5 2 (3/4, 4/5) = 0 := by
  have a : ⌊(19 / 4 : ℝ)⌋₊ = 4 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  have b : ⌊(11 / 2 : ℝ)⌋₊ = 5 := (Nat.floor_eq_iff (by norm_num)).mpr (by norm_num)
  norm_num [site, a, b]

example : 1 / (50 * Real.log 5) ≤ coincidenceProbability 5 (fun t => 2 * t) :=
  random_speed_lower_bound 5 (by decide) _

end MathlibExtTest.GameTheory.RandomSpeedCycle
