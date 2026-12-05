/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NontrivialCircuitAnalysis

open Cslib.Complexity.NontrivialCircuitAnalysis
open MetaMathlibExt.Complexity.NPComplete.CircuitSat (CircuitSatInstance CircuitSatFeasible
  WellFormed)

private def constantTruthClass : Set CircuitSatInstance := {c | c.2 = [(4, 0, 0)]}

-- Projections can change the arity; a constant circuit still computes true on the new input.
example : ClosedUnderProjections constantTruthClass := by
  rintro ⟨n, gates⟩ hc _ m p
  have hg : gates = [(4, 0, 0)] := hc
  subst gates
  refine ⟨(m, [(4, 0, 0)]), rfl, rfl, ?_, fun _ => rfl⟩
  simp [WellFormed]

private def emptyCircuit : CircuitSatInstance := (0, [])
private def constantTrue : CircuitSatInstance := (0, [(4, 0, 0)])
private def projection : CircuitSatInstance := (2, [(3, 0, 0)])
private def conjunction : CircuitSatInstance := (2, [(0, 0, 1)])
private def repeatedProjection : CircuitSatInstance := (2, [(3, 0, 0), (0, 2, 2)])

-- At arity zero there is one input, not zero; the empty gate list rejects it.
example : satisfyingAssignmentCount emptyCircuit = 0 := by decide +kernel
example : satisfyingAssignmentCount constantTrue = 1 := by decide +kernel
example : IsGapUNSATAnswer emptyCircuit false := by unfold IsGapUNSATAnswer; decide +kernel
example : ¬ IsGapUNSATAnswer emptyCircuit true := by unfold IsGapUNSATAnswer; decide +kernel
example : IsGapUNSATAnswer constantTrue true := by unfold IsGapUNSATAnswer; decide +kernel
example : ¬ IsGapUNSATAnswer constantTrue false := by unfold IsGapUNSATAnswer; decide +kernel

-- The unused input doubles the count. Exactly half is in the positive promise.
example : satisfyingAssignmentCount projection = 2 := by decide +kernel
example : satisfyingAssignmentCount repeatedProjection = 2 := by decide +kernel
example : IsGapUNSATAnswer projection true := by unfold IsGapUNSATAnswer; decide +kernel
example : ¬ IsGapUNSATAnswer projection false := by unfold IsGapUNSATAnswer; decide +kernel

-- A satisfiable circuit below the threshold is outside the promise.
example : satisfyingAssignmentCount conjunction = 1 := by decide +kernel
example : IsGapUNSATAnswer conjunction true := by unfold IsGapUNSATAnswer; decide +kernel
example : IsGapUNSATAnswer conjunction false := by unfold IsGapUNSATAnswer; decide +kernel
example : CircuitSatFeasible conjunction :=
  (satisfyingAssignmentCount_pos_iff _).mp (by decide +kernel)

-- The class, gate count and arity control scope independently of satisfiability.
example : ¬ InScope Set.univ id constantTrue := by
  intro h
  exact (by decide : ¬ (1 : ℕ) ≤ 0) h.2.2

example : ¬ InScope (∅ : Set CircuitSatInstance) (fun _ => 2) projection := by
  intro h
  exact h.1

-- Zero denominator and an estimate outside [0,1] are invalid. At size two,
-- error exactly 1/2 is allowed, but error 3/4 is not.
example : ¬ IsCAPPAnswer projection (0, 0) := by unfold IsCAPPAnswer; decide +kernel
example : IsCAPPAnswer repeatedProjection (0, 1) := by unfold IsCAPPAnswer; decide +kernel
example : ¬ IsCAPPAnswer repeatedProjection (5, 4) := by unfold IsCAPPAnswer; decide +kernel

private def allOfThree : CircuitSatInstance := (3, [(0, 0, 1), (0, 3, 2)])
private def notAllOfThree : CircuitSatInstance := (3, [(0, 0, 1), (0, 3, 2), (2, 4, 0)])
example : IsCAPPAnswer allOfThree (1, 8) := by unfold IsCAPPAnswer; decide +kernel
example : ¬ IsCAPPAnswer allOfThree (7, 8) := by unfold IsCAPPAnswer; decide +kernel
example : ¬ IsCAPPAnswer notAllOfThree (1, 8) := by unfold IsCAPPAnswer; decide +kernel

example : SavesEveryPolynomial (fun _ => 0) := by
  intro k
  exact ⟨0, fun _ _ => by simp⟩

example (C : Set CircuitSatInstance) (s : ℕ → ℕ) (h : IsNontrivialSAT C s) :
    IsNontrivialGapUNSAT C s := h.isNontrivialGapUNSAT

-- A fixed arity and gate count must not admit unbounded junk in the machine input.
example (k : ℕ) : circuitInputEncoding (0, [(4, k, k)]) =
    circuitInputEncoding (0, [(4, 0, 0)]) := rfl

example : [(0, 1, 2), (1, 2, 3), (2, 3, 400), (3, 1, 500), (5, 600, 700)].map
    clearUnusedGateArguments = [(0, 1, 2), (1, 2, 3), (2, 3, 0), (3, 1, 0), (5, 0, 0)] := rfl

example : ¬ SavesEveryPolynomial (fun n => 2 ^ n) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [Nat.pow_one] at h1
  have h2 : (N + 1 + 1) * 2 ^ (N + 1) ≤ 1 * 2 ^ (N + 1) := by rw [Nat.one_mul]; exact h1
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.two_pow_pos _)
  omega

example : ¬ ClosedUnderProjections ({projection} : Set CircuitSatInstance) := by
  intro h
  obtain ⟨d, hd, hd1, -⟩ :=
    h projection rfl (by unfold projection WellFormed; decide) 0 (fun _ => .inl true)
  rw [Set.mem_singleton_iff] at hd
  subst hd
  exact absurd hd1 (by unfold projection; decide)

-- The error tolerance alone accepts 3/2 in this case; the interval condition rejects it.
example : ¬ IsCAPPAnswer constantTrue (3, 2) := by unfold IsCAPPAnswer; decide +kernel

-- The same arity-indexed time bound governs the machine on the normalized input.
example (C : Set CircuitSatInstance) (s : ℕ → ℕ) (valid : CircuitSatInstance → Bool → Prop)
    (h : HasNontrivialAlgorithm C s valid) :
    ∃ M : Turing.TM2ComputableAux Bool Bool, ∃ t : ℕ → ℕ,
      SavesEveryPolynomial t ∧ ∀ c, InScope C s c → ∃ b, valid c b ∧
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((circuitInputEncoding c).map M.inputAlphabet.invFun)
          (some ((MetaMathlibExt.BitstringEncoding.bitEncode b).map M.outputAlphabet.invFun))
          (t c.1)) := h
