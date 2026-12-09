/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem1023

/-!
# Tests for the Theta bound in Erdős Problem 1023

The Theta bound splits into upper and lower `BigO` bounds, which persist
along the even and odd subsequences.

Source: Erdős Problems #1023, https://www.erdosproblems.com/1023;
Erdős Problems #447 (Kleitman [Kl71]), https://www.erdosproblems.com/447.
-/

namespace MathlibExtTest.Combinatorics.ErdosProblem1023

open Filter
open scoped Asymptotics
open MathlibExt.Combinatorics.ErdosProblem1023Wanted

example : (fun n : ℕ => (F n : ℝ)) =O[atTop]
    (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) :=
  thetaBound_holds.1

example : (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
    (fun n : ℕ => (F n : ℝ)) :=
  thetaBound_holds.2

private lemma even_tendsto : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id

private lemma odd_tendsto : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) tendsto_id

example : (fun n : ℕ => (F (2 * n) : ℝ)) =O[atTop]
    (fun n : ℕ => (2 : ℝ) ^ (2 * n) / ((2 * n : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
  thetaBound_holds.1.comp_tendsto even_tendsto

example : (fun n : ℕ => (2 : ℝ) ^ (2 * n + 1) / (((2 * n + 1 : ℕ)) : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
    (fun n : ℕ => (F (2 * n + 1) : ℝ)) :=
  thetaBound_holds.2.comp_tendsto odd_tendsto

end MathlibExtTest.Combinatorics.ErdosProblem1023
