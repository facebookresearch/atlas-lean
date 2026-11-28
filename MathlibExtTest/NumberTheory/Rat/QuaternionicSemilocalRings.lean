/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.QuaternionicSemilocalRings
public import MathlibExtTest.Algebra.Quaternion.RamifiedReducedTraceSets

/-!
# Tests for Koenigsmann's Proposition 6
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace QuaternionicSemilocalRingsTest

open QuaternionAlgebra

/-- $\infty \in \Delta_{-1,-1}$, so $5 \notin T_{-1,-1}$. -/
example : (5 : ℚ) ∉ reducedTraceSet ℚ (-1) (-1) + reducedTraceSet ℚ (-1) (-1) := by
  intro h
  have := (Rat.reducedTraceSet_add_reducedTraceSet_subset (by norm_num) (by norm_num) h).2
    ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- $2 \in \Delta_{-1,-1}$, so $1/2 \notin T_{-1,-1}$. -/
example : (1 / 2 : ℚ) ∉ reducedTraceSet ℚ (-1) (-1) + reducedTraceSet ℚ (-1) (-1) := by
  intro h
  have := (Rat.reducedTraceSet_add_reducedTraceSet_subset (by norm_num) (by norm_num) h).1 _
    RamifiedReducedTraceSetsTest.two_mem
  change padicNorm 2 (1 / 2 : ℚ) ≤ 1 at this
  have h2 : padicNorm 2 (1 / 2 : ℚ) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := padicNorm.padicNorm_p_of_prime (p := 2)
    rw [padicNorm.div, padicNorm.one]
    push_cast at h
    rw [h]
    norm_num
  rw [h2] at this
  norm_num at this

#check @Rat.reducedTraceSet_subset
#check @Rat.reducedTraceSet_add_reducedTraceSet_subset

end QuaternionicSemilocalRingsTest
