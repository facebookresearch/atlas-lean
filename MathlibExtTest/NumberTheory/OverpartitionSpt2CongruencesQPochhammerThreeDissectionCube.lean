/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionCube
import Mathlib.Tactic.NormNum

/-!
# Tests for the three-dissection of the cube of Euler's product

These tests apply the dissection at the nonzero arguments `1 / 2` and `Complex.I / 2`,
which both have norm less than one.

## References

Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Lemma 2.
-/

namespace MathlibExtTest.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionCube

open MetaMathlibExt QPochhammer

private noncomputable def f (q : ℂ) (k : ℕ) : ℂ :=
  qPochhammerInfRaw (q ^ k) (q ^ k)

private noncomputable def dissection (q : ℂ) : ℂ :=
  f q 6 * f q 9 ^ 6 / (f q 3 * f q 18 ^ 3) +
    4 * q ^ 3 * f q 3 ^ 2 * f q 18 ^ 6 / (f q 6 ^ 2 * f q 9 ^ 3) -
    3 * q * f q 9 ^ 3

example : f (1 / 2) 1 ^ 3 = dissection (1 / 2) := by
  simpa only [f, dissection, pow_one] using
    qPochhammer_three_dissection_cube (1 / 2) (by norm_num)

example : f (Complex.I / 2) 1 ^ 3 = dissection (Complex.I / 2) := by
  simpa only [f, dissection, pow_one] using
    qPochhammer_three_dissection_cube (Complex.I / 2) (by norm_num [norm_div])

end MathlibExtTest.NumberTheory.OverpartitionSpt2CongruencesQPochhammerThreeDissectionCube
