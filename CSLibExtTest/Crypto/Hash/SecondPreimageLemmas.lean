/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Hash.SecondPreimageLemmas

namespace Cslib.Crypto.Framework

open Cslib.Probability.PMF Finset MetaMathlibExt.ComplexityTheory

local notation "Bits[" n "]" => (Fin n → Bool)

private noncomputable abbrev unkeyedHash {n d : ℕ} (H : Bits[n] → Bits[d]) :
    HashFamily Unit Bits[n] Bits[d] :=
  ⟨PMF.pure (), fun _ => H⟩

private noncomputable abbrev uniformTargetFinder {n k : ℕ}
    (A : Bits[n] → Bits[k] → Bits[n]) : CollisionFinder Unit Bits[n] (Bits[n] × Bits[k]) :=
  ⟨uniformOfFintype _, fun _ p => (p.1, A p.1 p.2)⟩

private theorem oneBit_eq_iff {a b : Bits[1]} : a = b ↔ a 0 = b 0 := by
  constructor
  · exact fun h => congrFun h 0
  · intro h
    funext i
    fin_cases i
    exact h

-- The identity hash cannot agree on distinct messages, regardless of the answer.
example (A : Bits[1] → Bits[0] → Bits[1]) :
    collAdvantage (unkeyedHash id) (uniformTargetFinder A) = 0 := by
  rw [collAdvantage_uniformTarget_eq, winProb_map_uniform]
  simp

-- For a constant hash, flipping the bit always wins: both one-bit messages pass.
example : collAdvantage (unkeyedHash fun (_ : Bits[1]) (_ : Fin 1) => false)
    (uniformTargetFinder fun m (_ : Bits[0]) _ => !(m 0)) = 1 := by
  rw [collAdvantage_uniformTarget_eq _ (fun m (_ : Bits[0]) _ => !(m 0)), winProb_map_uniform]
  norm_num [oneBit_eq_iff, Fintype.card_prod, Fintype.card_fun]

-- A constant-zero answer wins just for the one-bit target 1; the tape is empty.
example : collAdvantage (unkeyedHash fun (_ : Bits[1]) (_ : Fin 1) => false)
    (uniformTargetFinder fun _ (_ : Bits[0]) _ => false) = 1 / 2 := by
  rw [collAdvantage_uniformTarget_eq _ (fun _ (_ : Bits[0]) _ => false), winProb_map_uniform]
  have hFilter : (univ.filter fun p : Bits[1] × Bits[0] =>
      decide (p.1 ≠ (fun _ => false) ∧ (fun _ : Fin 1 => false) = (fun _ => false)) = true) =
        {(fun _ => true, fun i => Fin.elim0 i)} := by
    ext ⟨m, r⟩
    simp [oneBit_eq_iff, Subsingleton.elim r (fun i => Fin.elim0 i)]
  rw [hFilter]
  norm_num [Fintype.card_prod, Fintype.card_fun]

private def flipOnCoin (m r : Bits[1]) : Bits[1] := if r 0 then (fun _ => !(m 0)) else m

-- There are four equally likely target/tape pairs. Both targets win with tape 1; neither
-- target wins with tape 0. This exercises a coin that changes the result for a fixed message.
example : collAdvantage (unkeyedHash fun (_ : Bits[1]) (_ : Fin 1) => false)
    (uniformTargetFinder flipOnCoin) = 1 / 2 := by
  rw [collAdvantage_uniformTarget_eq, winProb_map_uniform]
  have hFilter : (univ.filter fun p : Bits[1] × Bits[1] =>
      decide (p.1 ≠ flipOnCoin p.1 p.2 ∧ (fun _ : Fin 1 => false) = (fun _ => false)) = true) =
        univ.product {(fun _ => true)} := by
    ext ⟨m, r⟩
    cases hr : r 0 <;> simp [flipOnCoin, oneBit_eq_iff, hr]
  have hCard : ((univ : Finset Bits[1]).product {(fun _ : Fin 1 => true)}).card = 2 := by
    calc
      _ = (univ : Finset Bits[1]).card * ({(fun _ => true)} : Finset Bits[1]).card :=
        Finset.card_product _ _
      _ = 2 := by simp
  rw [hFilter, hCard]
  norm_num [Fintype.card_prod, Fintype.card_fun]

-- At width zero even a constant hash has no second preimage distinct from the target.
example (A : Bits[0] → Bits[1] → Bits[0]) :
    collAdvantage (unkeyedHash fun _ (_ : Fin 1) => false) (uniformTargetFinder A) = 0 := by
  rw [collAdvantage_uniformTarget_eq, winProb_map_uniform]
  have hEmpty : (univ.filter fun p : Bits[0] × Bits[1] =>
      decide (p.1 ≠ A p.1 p.2 ∧ (fun _ : Fin 1 => false) = (fun _ => false)) = true) = ∅ := by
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
