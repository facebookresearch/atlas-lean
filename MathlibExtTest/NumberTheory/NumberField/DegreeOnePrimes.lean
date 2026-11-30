/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.DegreeOnePrimes

open MetaMathlibExt.DegreeOnePrimes

-- `y^p = y` in `ZMod p` itself.
example (y : ZMod 5) (h : y ^ 5 = y) : y ∈ Set.range (ZMod.castHom (dvd_refl 5) (ZMod 5)) :=
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  mem_range_castHom_of_pow_eq h
