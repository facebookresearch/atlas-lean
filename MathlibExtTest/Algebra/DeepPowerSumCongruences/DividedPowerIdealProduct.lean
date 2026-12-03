/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerSpan

open MetaMathlibExt

-- The product is a nonzero ideal in a ring with additive torsion.
example : IsDividedPowerIdeal
    (Ideal.span {(2 : ZMod 16)} * Ideal.span {(2 : ZMod 16)}) ∧
    (4 : ZMod 16) ∈ Ideal.span {(2 : ZMod 16)} * Ideal.span {(2 : ZMod 16)} := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let I := Ideal.span {(2 : ZMod 16)}
  have htwo : (2 : ZMod 16) ∈ I := Ideal.subset_span (Set.mem_singleton _)
  have hI : IsDividedPowerIdeal I := by
    apply (isDividedPowerIdeal_span_iff (p := 2) (A := ZMod 16) ?_ _).2
    · intro a ha
      have heq : a = 2 := Set.mem_singleton_iff.mp ha
      subst a
      exact ⟨2, htwo, by decide⟩
    · intro n hn
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow (d := 4) Nat.prime_two (by decide)).mpr hn
  exact ⟨hI.mul I, (show (2 : ZMod 16) * 2 = 4 by decide) ▸ Ideal.mul_mem_mul htwo htwo⟩
