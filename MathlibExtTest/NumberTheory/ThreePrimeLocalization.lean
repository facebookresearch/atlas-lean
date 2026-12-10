/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreePrimeLocalization

example (I : Ideal (ZMod (2*3*5))) (hi : I.IsPrime) :
    I = Ideal.span {2} ∨ I = Ideal.span {3} ∨ I = Ideal.span {5} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ((ZMod.three_prime_spectrum_localization (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) (by decide)).1 I).mp hi
