/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Hash.SecondPreimage

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF Finset MetaMathlibExt.ComplexityTheory

local notation "Bits[" n "]" => (Fin n → Bool)

private theorem oneBit_eq_iff {a b : Bits[1]} : a = b ↔ a 0 = b 0 := by
  constructor
  · exact fun h => congrFun h 0
  · intro h
    funext i
    fin_cases i
    exact h

-- The identity hash cannot agree on distinct messages, regardless of the answer.
example (A : Bits[1] → Bits[0] → Bits[1]) :
    winProb ((uniformOfFintype (Bits[1] × Bits[0])).map fun p =>
      decide (p.1 ≠ A p.1 p.2 ∧ p.1 = A p.1 p.2)) = 0 := by
  rw [winProb_map_uniform]
  simp

-- For a constant hash, flipping the bit always wins: both one-bit messages pass.
example : winProb ((uniformOfFintype (Bits[1] × Bits[0])).map fun p =>
    decide (p.1 ≠ (fun _ => !(p.1 0)) ∧ (false : Bool) = false)) = 1 := by
  rw [winProb_map_uniform]
  norm_num [oneBit_eq_iff, Fintype.card_prod, Fintype.card_fun]

-- A constant-zero answer wins just for the one-bit target 1; the tape is empty.
example : winProb ((uniformOfFintype (Bits[1] × Bits[0])).map fun p =>
    decide (p.1 ≠ (fun _ => false) ∧ (false : Bool) = false)) = 1 / 2 := by
  rw [winProb_map_uniform]
  have hFilter : (univ.filter fun p : Bits[1] × Bits[0] =>
      decide (p.1 ≠ (fun _ => false) ∧ (false : Bool) = false) = true) =
        {(fun _ => true, fun i => Fin.elim0 i)} := by
    ext ⟨m, r⟩
    simp [oneBit_eq_iff, Subsingleton.elim r (fun i => Fin.elim0 i)]
  rw [hFilter]
  norm_num [Fintype.card_prod, Fintype.card_fun]

-- At width zero even a constant hash has no second preimage distinct from the target.
example (A : Bits[0] → Bits[1] → Bits[0]) :
    winProb ((uniformOfFintype (Bits[0] × Bits[1])).map fun p =>
      decide (p.1 ≠ A p.1 p.2 ∧ (false : Bool) = false)) = 0 := by
  rw [winProb_map_uniform]
  have hEmpty : (univ.filter fun p : Bits[0] × Bits[1] =>
      decide (p.1 ≠ A p.1 p.2 ∧ (false : Bool) = false) = true) = ∅ := by
    ext p
    constructor
    · intro hp
      exact False.elim ((of_decide_eq_true (mem_filter.mp hp).2).1 (Subsingleton.elim _ _))
    · simp
  rw [hEmpty]
  simp

-- A security client obtains the negligible bound without opening the definition.
example {out : ℕ → ℕ} {H : (n : ℕ) → Bits[n] → Bits[out n]}
    (h : SecondPreimageResistant H) (q : Polynomial ℕ)
    (A : (n : ℕ) → Bits[n] → Bits[q.eval n] → Bits[n])
    {run : List Bool × List Bool × List Bool → List Bool} (hrun : IsPolyTime run)
    (hA : ∀ n m r,
      List.ofFn (A n m r) = run (List.replicate n true, List.ofFn m, List.ofFn r)) :
    NegligibleAdv fun n => winProb ((uniformOfFintype (Bits[n] × Bits[q.eval n])).map fun p =>
      decide (p.1 ≠ A n p.1 p.2 ∧ H n p.1 = H n (A n p.1 p.2))) :=
  h.negligible q A hrun hA

end Cslib.Crypto.Framework
