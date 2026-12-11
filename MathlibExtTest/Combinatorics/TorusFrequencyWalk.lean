/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TorusFrequencyWalk
import Mathlib.Tactic

/-! # Multiplicities and displaced modes on small tori

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3.1, Construction 4.25, pp. 103–104; the following finite checks of the listed generators, spectral weights and reversal are local calculations.
-/

open Combinatorics.TorusWalk Finset

-- At the origin the identity, shear and rotation all return to the start. In modulus one
-- the translations return there as well. Counting distinct neighbors would give one loop.
example : multiplicity false (0 : Torus 5) 0 = 3 ∧ multiplicity false (0 : Torus 1) 0 = 5 := by
  decide

-- The shear takes (1,2) to frequency (3,2) modulo five, but its inverse does not.
example : let f := mode ((1, 2) : Torus 5)
    coeff (walk false f) (3, 2) = 1 / 5 ∧ coeff (walk true f) (3, 2) = 0 := by
  intro f; constructor
  · rw [(frequency_step f 3 2).1]; simp (config := { decide := true }) [f, coeff_mode]
  · rw [(frequency_step f 3 2).2]; simp (config := { decide := true }) [f, coeff_mode]

private lemma sign_two : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
  have h : (∑ x : ZMod 2, ZMod.stdAddChar ((1 : ZMod 2) * x)) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 2 (by decide : (1 : ZMod 2) ≠ 0))
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide] at h
  simp [AddChar.map_zero_eq_one] at h; linear_combination h

-- The sheared frequency equals the input for (1,0), but not for (0,1).
example : 25 * energy (walk false (mode ((1, 0) : Torus 2))) = 5 ∧
    25 * energy (walk false (mode ((0, 1) : Torus 2))) = 3 := by
  constructor
  · rw [(mode_energy 1 0 (by decide)).2.1]; norm_num [sign_two, AddChar.map_zero_eq_one]
  · rw [(mode_energy 0 1 (by decide)).2.1]; norm_num [sign_two, AddChar.map_zero_eq_one]
