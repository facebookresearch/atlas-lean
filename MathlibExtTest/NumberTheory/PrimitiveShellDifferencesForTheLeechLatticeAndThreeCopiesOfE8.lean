/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveShellDifferencesForTheLeechLatticeAndThreeCopiesOfE8

import Mathlib

open MetaMathlibExt

example : (179280 : ℤ) < 196560 := by
  have h := primitive_shell_differences_for_the_leech_lattice_and_three_copies_of_e8
  rw [← h.1, ← h.2.1]
  decide +kernel
