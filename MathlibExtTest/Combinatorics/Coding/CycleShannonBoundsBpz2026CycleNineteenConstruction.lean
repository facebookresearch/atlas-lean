/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction

/-!
# Tests for the Buys–Polak–Zuiddam code for the nineteen-cycle

The code of length 16384 gives the matching lower bound on the Shannon capacity of the
nineteen-cycle; it is strictly larger than the 4096-th power of the 7666-word base code, so
its rate beats the rate of that base code; and two distinct words of it differ by at least
two modulo 19 in some coordinate.
-/

namespace MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

/-- The code gives the rate lower bound $c^{1/16384}$ for the capacity of the nineteen-cycle. -/
example :
    ENNReal.rpow (bpzC19Pi4096.code.toNat : ENNReal) ((16384 : ℝ)⁻¹) ≤
      shannonCapacityCycle 19 :=
  cycleConstruction_implies_lowerBound 19 16384 _ (by norm_num)
    bpz2026CycleNineteenConstruction

/-- The code has more than $7666^{4096}$ words: the twelve squarings beat the product of 4096
copies of the 7666-word code in length four. -/
example : ∃ A : Finset (Fin 16384 → ZMod 19), IsCycleCode 19 A ∧ 7666 ^ 4096 < A.card := by
  obtain ⟨A, hA, hcard⟩ := bpz2026CycleNineteenConstruction
  refine ⟨A, hA, ?_⟩
  rw [hcard]
  decide +kernel

/-- Two distinct words of the code differ by neither $-1$, $0$ nor $1$ in some coordinate. -/
example : ∃ A : Finset (Fin 16384 → ZMod 19), A.card = bpzC19Pi4096.code.toNat ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ i, a i - b i ≠ -1 ∧ a i - b i ≠ 0 ∧ a i - b i ≠ 1 := by
  obtain ⟨A, hA, hcard⟩ := bpz2026CycleNineteenConstruction
  refine ⟨A, hcard, fun a ha b hb hab => ?_⟩
  by_contra h
  refine hab (isCycleCode_iff_eq_of_confusable.mp hA a ha b hb fun i => ?_)
  by_cases h₁ : a i - b i = -1
  · exact Or.inl h₁
  by_cases h₀ : a i - b i = 0
  · exact Or.inr (Or.inl h₀)
  exact Or.inr (Or.inr (Classical.byContradiction fun h₂ => h ⟨i, h₁, h₀, h₂⟩))

end MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction
