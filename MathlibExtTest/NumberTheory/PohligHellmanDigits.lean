/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PohligHellmanDigits
import Mathlib.Algebra.Field.ZMod

open MathlibExt.NumberTheory

-- In a cyclic subgroup of order 16, exponent 11 has low digit 3 and high digit 2 in base 4.
example (g : (ZMod 17)ˣ) (hg : orderOf g = 16) :
    (g ^ 4) ^ 3 = (g ^ 11) ^ 4 ∧ (g ^ 4) ^ 2 = g ^ 11 / g ^ 3 :=
  ((pohlig_hellman_split g (A := 4) (B := 4) (x := 11) (by decide) (by decide) hg
    (by decide)).2.2 3 (by decide) 2 (by decide)).2 ⟨rfl,rfl⟩

#print axioms pohlig_hellman_split
