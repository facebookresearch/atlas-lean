/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Quantum.OneWayPuzzle

/-! # Regression tests for one-way puzzles -/

namespace Cslib.OneWayPuzzleWanted

variable {α : Type} [MetaMathlibExt.BitstringEncoding α]

/-- The working qubits are the input bits and the ancillas. -/
example (A : QuantumProcedure α) (x : List Bool) :
    A.qubits x = x.length + A.ancillas.eval x.length := rfl

/-- The event that always holds has probability one. -/
example (A : QuantumProcedure α) (x : List Bool) : A.eventProb x (fun _ => true) = 1 := by
  unfold QuantumProcedure.eventProb
  simpa using A.sum_outcomeProb x

/-- The event that never holds has probability zero. -/
example (A : QuantumProcedure α) (x : List Bool) : A.eventProb x (fun _ => false) = 0 := by
  unfold QuantumProcedure.eventProb
  simp

/-- Event probabilities are nonnegative. -/
example (A : QuantumProcedure α) (x : List Bool) (event : α → Bool) :
    0 ≤ A.eventProb x event := by
  unfold QuantumProcedure.eventProb
  refine Finset.sum_nonneg fun y _ => ?_
  split
  · exact A.outcomeProb_nonneg x y
  · exact le_rfl

/-- With empty advice at `n = 0`, the framed empty puzzle has length `3`. -/
example (A : NonuniformAdversary) (h : A.advice 0 = []) : (A.input 0 []).length = 3 := by
  simp [NonuniformAdversary.input_length, h]

/-- With the same advice at `n` and `n + 1`, the framed input grows by `12`. -/
example (A : NonuniformAdversary) (n : ℕ) (s : List Bool) (h : A.advice (n + 1) = A.advice n) :
    (A.input (n + 1) s).length = (A.input n s).length + 12 := by
  rw [NonuniformAdversary.input_length, NonuniformAdversary.input_length, h]
  ring

/-- A classical-advice adversary viewed as a quantum-advice adversary has no advice qubits. -/
example (A : NonuniformAdversary) (n : ℕ) :
    (QuantumAdviceAdversary.ofNonuniform A).adviceQubits.eval n = 0 := by
  simp [QuantumAdviceAdversary.ofNonuniform]

/-- The event that always holds has probability one for a quantum-advice adversary. -/
example (A : QuantumAdviceAdversary) (n : ℕ) (s : List Bool) :
    A.eventProb n s (fun _ => true) = 1 := by
  unfold QuantumAdviceAdversary.eventProb
  simpa using A.sum_outcomeProb n s

/-- The event that never holds has probability zero for a quantum-advice adversary. -/
example (A : QuantumAdviceAdversary) (n : ℕ) (s : List Bool) :
    A.eventProb n s (fun _ => false) = 0 := by
  unfold QuantumAdviceAdversary.eventProb
  simp

/-- An empty advice register gives the classical-advice adversary's event probabilities. -/
example (A : NonuniformAdversary) (n : ℕ) (s : List Bool) (event : List Bool → Bool) :
    (QuantumAdviceAdversary.ofNonuniform A).eventProb n s event =
      A.procedure.eventProb (A.input n s) event :=
  QuantumAdviceAdversary.eventProb_ofNonuniform A n s event

/-- Quantum-advice security gives classical-advice security. -/
example (S : QuantumProcedure (List Bool × List Bool)) (V : List Bool → List Bool → Bool)
    (h : oneWayPuzzleQuantumAdvice S V) : oneWayPuzzle S V :=
  oneWayPuzzle_of_oneWayPuzzleQuantumAdvice h

/-- Quantum-advice security requires a computable verifier. -/
example (S : QuantumProcedure (List Bool × List Bool)) (V : List Bool → List Bool → Bool)
    (h : oneWayPuzzleQuantumAdvice S V) : Computable₂ V :=
  h.1
end Cslib.OneWayPuzzleWanted
