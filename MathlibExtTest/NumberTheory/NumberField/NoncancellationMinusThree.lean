/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.NoncancellationMinusThree

open MathlibExt.NumberTheory

#print axioms minus_three_ideal_noncancellation

example : (⟨1, 1⟩ : Zsqrtd (-3)) ^ 2 = ⟨-2, 2⟩ := by decide +kernel
