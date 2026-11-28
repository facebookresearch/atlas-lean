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

/-- $3 \in T_{-1,-1}$: $3$ is an integer in $[-4, 4]$. -/
example : (3 : ℚ) ∈ reducedTraceSet ℚ (-1) (-1) + reducedTraceSet ℚ (-1) (-1) := by
  rw [Rat.reducedTraceSet_add_reducedTraceSet (by norm_num) (by norm_num)]
  exact ⟨by exact_mod_cast Rat.intCast_mem_integralAtPrimes _ 3,
    fun _ => ⟨by norm_num, by norm_num⟩⟩

/-- $-4 = -2 - 2 \in T_{-1,-1}$. -/
example : (-4 : ℚ) ∈ reducedTraceSet ℚ (-1) (-1) + reducedTraceSet ℚ (-1) (-1) :=
  Rat.subset_reducedTraceSet_add_reducedTraceSet (by norm_num) (by norm_num)
    ⟨by exact_mod_cast Rat.intCast_mem_integralAtPrimes _ (-4),
      fun _ => ⟨by norm_num, by norm_num⟩⟩

/-- Every integer lies in $T_{2,3}$: as $2 > 0$, $\infty \notin \Delta_{2,3}$. -/
example (m : ℤ) : (m : ℚ) ∈ reducedTraceSet ℚ 2 3 + reducedTraceSet ℚ 2 3 := by
  rw [Rat.reducedTraceSet_add_reducedTraceSet (by norm_num) (by norm_num)]
  exact ⟨Rat.intCast_mem_integralAtPrimes _ m, fun h => absurd h.1 (by norm_num)⟩

/-- Koenigsmann's $\mathbb{Z}_{(\infty)}$. -/
example : Rat.integralAtPlace ⊤ = Set.Icc (-4) 4 := rfl

/-- The form over the places of $\Delta_{a,b}$. -/
example : reducedTraceSet ℚ (-1) (-1) + reducedTraceSet ℚ (-1) (-1) =
    ⋂ v ∈ Rat.quaternionNonsplitPlaces (-1) (-1), Rat.integralAtPlace v :=
  Rat.reducedTraceSet_add_reducedTraceSet_eq_iInter (by norm_num) (by norm_num)

#check @Rat.reducedTraceSet_subset
#check @Rat.reducedTraceSet_add_reducedTraceSet_subset
#check @Rat.mem_reducedTraceSet_of_not_isSquare
#check @Rat.not_isSquare_of_norm_eq_zpow
#check @Rat.not_isSquare_sq_sub_four_of_toZModPow
#check @Rat.exists_forall_norm_sub_lt_mem_reducedTraceSet
#check @Rat.subset_reducedTraceSet_add_reducedTraceSet
#check @Rat.reducedTraceSet_add_reducedTraceSet
#check @Rat.integralAtPlace
#check @Rat.reducedTraceSet_add_reducedTraceSet_eq_iInter

end QuaternionicSemilocalRingsTest
