/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.NumberTheory.PowerWeightedDavenportPrime

/-! # Tests for the Davenport bound with prime-exponent unit weights -/

namespace MetaMathlibExt

private abbrev HasCubeWeightedZeroSum (x : Fin 3 → ZMod 7) : Prop :=
  ∃ I : Finset (Fin 3), I.Nonempty ∧ ∃ a : Fin 3 → ZMod 7,
    (∀ i ∈ I, ∃ u : ZMod 7, IsUnit u ∧ a i = u ^ 3) ∧ ∑ i ∈ I, a i * x i = 0

-- The zero entry is a singleton with unit-cube weight 1.
example : HasCubeWeightedZeroSum ![2, 0, 4] := by
  refine ⟨{1}, ⟨1, by simp⟩, fun _ => 1, fun _ _ => ⟨1, isUnit_one, by simp⟩, ?_⟩
  decide

-- The entries 2 and -2 are in the same coset: (-1)^3 carries one to the other.
example : HasCubeWeightedZeroSum ![2, -2, 4] := by
  refine ⟨{0, 1}, ⟨0, by simp⟩, fun _ => 1, fun _ _ => ⟨1, isUnit_one, by simp⟩, ?_⟩
  decide

-- Unit cubes are exactly ±1, so 1, 2, and 4 are in distinct cosets. All three
-- are needed: none of the terms is zero and no signed pair sums to zero.
example : (∀ u : ZMod 7, u ≠ 0 → u ^ 3 = 1 ∨ u ^ 3 = -1) ∧
    (∀ i j : Fin 3, i ≠ j →
      (![1, 2, 4] : Fin 3 → ZMod 7) i ≠ (![1, 2, 4] : Fin 3 → ZMod 7) j ∧
      (![1, 2, 4] : Fin 3 → ZMod 7) i ≠ -(![1, 2, 4] : Fin 3 → ZMod 7) j) := by
  decide

-- In these three cosets, the representatives themselves sum to 7.
example : HasCubeWeightedZeroSum ![1, 2, 4] := by
  refine ⟨Finset.univ, ⟨0, by simp⟩, fun _ => 1, fun _ _ => ⟨1, isUnit_one, by simp⟩, ?_⟩
  decide

-- Client: length three suffices for an arbitrary sequence modulo 7.
example (x : Fin 3 → ZMod 7) : HasCubeWeightedZeroSum x := by
  have h := davenport_unit_pow_le (k := 3) (p := 7) Nat.prime_three (by decide) (by decide)
    (by decide) (by decide)
  simpa only [HasCubeWeightedZeroSum, Set.mem_ofPred_eq, smul_eq_mul] using h.2 x

end MetaMathlibExt
