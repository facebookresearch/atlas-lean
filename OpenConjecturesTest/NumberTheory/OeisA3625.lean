/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA3625.Statement
public import Mathlib.Tactic.NormNum


@[expose] public section

open OpenConjectures.NumberTheory.OeisA3625

example : IsPrimeThreeFiveSixModSeven 3 := by
  unfold IsPrimeThreeFiveSixModSeven
  decide
example : IsPrimeThreeFiveSixModSeven 5 := by
  unfold IsPrimeThreeFiveSixModSeven
  decide
example : IsPrimeThreeFiveSixModSeven 13 := by
  unfold IsPrimeThreeFiveSixModSeven
  decide
example : ¬ IsPrimeThreeFiveSixModSeven 2 := by
  unfold IsPrimeThreeFiveSixModSeven
  decide
example : ¬ IsPrimeThreeFiveSixModSeven 7 := by
  unfold IsPrimeThreeFiveSixModSeven
  decide
example : ¬ IsPrimeThreeFiveSixModSeven 10 := by
  unfold IsPrimeThreeFiveSixModSeven
  decide
