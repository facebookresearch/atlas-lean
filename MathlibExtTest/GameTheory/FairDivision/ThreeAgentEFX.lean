/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.ThreeAgentEFX
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for complete EFX allocations for three additive agents

* The theorem applies to every additive instance, here three agents valuing four goods at
  `i + g + 1`.
* Its form for real values, `exists_isEFX_fin_three`, gives an `Indivisible.IsEFX` allocation,
  as `Indivisible.exists_isEFX_fin_two` does for two agents: here for the same values, and for two
  goods that only agent `0` values.
-/

open Finset MathlibExt.GameTheory.FairDivision
open MathlibExt.GameTheory.FairDivision.PartialEFXAllocation
open MathlibExt.GameTheory.FairDivision.ThreeAgentEFX
open scoped NNReal

namespace MathlibExtTest.GameTheory.FairDivision.ThreeAgentEFX

-- Agent `i` values good `g` at `i + g + 1`.
private noncomputable def w : Fin 3 → Fin 4 → ℝ≥0 := fun i g => ((i : ℕ) + (g : ℕ) + 1 : ℕ)

private noncomputable def v₃ : ValuationProfile (Fin 3) (Fin 4) :=
  ⟨fun i S => ∑ g ∈ S, w i g, fun _ _ _ h => sum_le_sum_of_subset h, fun _ => sum_empty⟩

-- The theorem gives a complete EFX allocation of the four goods.
example : ∃ X : PartialAllocation (Fin 3) (Fin 4), IsComplete X ∧ (partialEFXPredicate v₃ X).val :=
  exists_isComplete_partialEFXPredicate v₃ fun i S => by
    change ∑ g ∈ S, w i g = ∑ g ∈ S, ∑ x ∈ ({g} : Finset (Fin 4)), w i x
    simp

-- The same values as real numbers: an EFX allocation in the sense of `Indivisible.IsEFX`.
example : ∃ A : Fin 4 → Fin 3,
    Indivisible.IsEFX (fun (i : Fin 3) (g : Fin 4) => ((i : ℕ) + (g : ℕ) + 1 : ℝ)) A :=
  exists_isEFX_fin_three _ fun _ _ => by positivity

-- Two goods that only agent `0` values.
example : ∃ A : Fin 2 → Fin 3,
    Indivisible.IsEFX (fun (i : Fin 3) (_ : Fin 2) => if i = 0 then (1 : ℝ) else 0) A :=
  exists_isEFX_fin_three _ fun i _ => by split_ifs <;> norm_num

end MathlibExtTest.GameTheory.FairDivision.ThreeAgentEFX
