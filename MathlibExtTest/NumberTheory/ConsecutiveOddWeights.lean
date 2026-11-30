/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.PadicValNat
import MathlibExt.NumberTheory.ConsecutiveOddWeights

namespace MetaMathlibExt

-- Modulo six, the odd part is 3: constant weight 3 suffices for every pair.
example : ∀ x : Fin 2 → ZMod 6, ∃ s t : Fin 2, s ≤ t ∧
    ∑ i ∈ Finset.Icc s t, (3 : ZMod 6) * x i = 0 := by
  decide

-- Modulo four, the sequence (2, 1, 2) obstructs every choice of odd weights.
example : ¬ ∃ s t : Fin 3, s ≤ t ∧ ∃ a : Fin 3 → ZMod 4,
    (∀ i ∈ Finset.Icc s t, Odd (a i).val) ∧
      ∑ i ∈ Finset.Icc s t, a i * (if i = 1 then 1 else 2) = 0 := by
  decide

-- Client example: with all odd residues as weights, the constant for modulus 12 is 4.
example : IsLeast {k : ℕ | 0 < k ∧ ∀ x : Fin k → ZMod 12, ∃ s t : Fin k, s ≤ t ∧
    ∃ a : Fin k → ZMod 12, (∀ i ∈ Finset.Icc s t, Odd (a i).val) ∧
      ∑ i ∈ Finset.Icc s t, a i • x i = 0} 4 := by
  have hval : padicValNat 2 12 = 2 := congrArg Prod.fst
    (Nat.maxPowDvdDiv_of_pow_mul_eq (by decide) (show 2 ^ 2 * 3 = 12 by decide) (by decide))
  have hm : ((12 / 2 ^ padicValNat 2 12 : ℕ) : ZMod 12) ∈ {a | Odd a.val} := by
    rw [hval]
    decide
  simpa only [hval, Set.mem_ofPred_eq, show (2 : ℕ) ^ 2 = 4 by decide] using
    consecutive_odd_weights (n := 12) (by decide) (by decide) {a | Odd a.val} hm (fun _ h => h)

end MetaMathlibExt
