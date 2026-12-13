/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoMomentsOfOneMoreShiftOnTheSieveWheel

import Mathlib

open Finset

example :
    let h : Finset ℕ := {0, 2, 6}
    ((range 210).filter fun n ↦ ∀ a ∈ h, (n + a).Coprime 210).card = 8 :=
  MetaMathlibExt.two_moments_of_one_more_shift_on_the_sieve_wheel.1
