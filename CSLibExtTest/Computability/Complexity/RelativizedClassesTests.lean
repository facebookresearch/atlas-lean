/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.RelativizedClasses
public import CSLibExt.Logics.Propositional.CookReckhowProperties

/-! Tests for the classes relative to an oracle: the run of a space-bounded oracle machine
(configurations are cut at the space bound, and the queries read the configuration), the
two-prover game (each prover sees only its own messages, and an overlong message rejects), and
Boolean oracle circuits (gate values, forward references, oracle gates and the size measure), with
a language that has such circuits of size `1` but not of size `0`. Each class also contains the
language that accepts every bitstring, through machines that make no use of the oracle, which
checks the bounds and counting conventions of its definition. -/

namespace Cslib.Complexity.Classes

open MetaMathlibExt (BitstringEncoding)

/-! ### Space-bounded oracle machines -/

/-- A machine that appends each oracle answer to its configuration: with the always-true oracle,
two steps give two bits. -/
example : spaceOracleRun (fun _ => true) 3 (fun _ => []) (fun p => p.1.2 ++ [p.2]) [] 2 =
    [true, true] := rfl

/-- The same machine after five steps: the configuration is cut at the space bound `3`. -/
example : spaceOracleRun (fun _ => true) 3 (fun _ => []) (fun p => p.1.2 ++ [p.2]) [] 5 =
    [true, true, true] := rfl

/-- Queries read the configuration: the machine asks its current configuration, and the oracle
answers true exactly on bitstrings of even length, so the answers alternate. -/
example : spaceOracleRun (fun q => q.length % 2 == 0) 5 (fun p => p.2)
    (fun p => p.1.2 ++ [p.2]) [] 3 = [true, false, true] := rfl

/-- The step reads the input: a machine that copies the input into its configuration. -/
example : spaceOracleRun (fun _ => false) 4 (fun _ => []) (fun p => p.1.1) [true, false] 1 =
    [true, false] := rfl

/-! ### Two-prover games -/

/-- Zero rounds: the outcome is the verifier's decision on the empty transcript. -/
example : MIPGame 10 (fun _ => ([], [])) (fun p => p.2.2 == []) (fun _ => []) (fun _ => [])
    [] [] 0 [] [] [] = true := rfl

/-- One round with provers that echo the last message they received: the verifier's transcript
records both messages and both replies, in order. -/
example : MIPGame 10 (fun _ => ([true], [false]))
    (fun p => p.2.2 == [[true], [true], [false], [false]])
    (fun v => v.getLastD []) (fun v => v.getLastD []) [] [] 1 [] [] [] = true := rfl

/-- Each prover sees only its own messages: prover `2` replies with the number of bitstrings in
its view, which holds only the message sent to it, so it replies `[true]` (one bitstring). -/
example : MIPGame 10 (fun _ => ([true, true], [false]))
    (fun p => p.2.2 == [[true, true], [], [false], [true]])
    (fun _ => []) (fun v => List.replicate v.length true) [] [] 1 [] [] [] = true := rfl

/-- A message longer than the cap rejects, whatever the decision function. -/
example : MIPGame 1 (fun _ => ([true, true], [])) (fun _ => true) (fun _ => []) (fun _ => [])
    [] [] 1 [] [] [] = false := rfl

/-! ### Boolean oracle circuits -/

/-- A conjunction of the two inputs. -/
example : boolOracleCircuitEval (fun _ => false)
    [BoolOracleGate.var 0, BoolOracleGate.var 1, BoolOracleGate.andGate 0 1]
    (fun i : Fin 2 => decide (i.val = 0)) = false := rfl

/-- A disjunction of the two inputs. -/
example : boolOracleCircuitEval (fun _ => false)
    [BoolOracleGate.var 0, BoolOracleGate.var 1, BoolOracleGate.orGate 0 1]
    (fun i : Fin 2 => decide (i.val = 0)) = true := rfl

/-- An oracle gate queries the values of its predecessors in the listed order: here the query
is `x₁ x₀ = [false, true]`, on which the oracle is true. -/
example : boolOracleCircuitEval (fun q => q == [false, true])
    [BoolOracleGate.var 0, BoolOracleGate.var 1, BoolOracleGate.queryGate [1, 0]]
    (fun i : Fin 2 => decide (i.val = 0)) = true := rfl

/-- The same circuit with the predecessors in the other order queries `[true, false]`. -/
example : boolOracleCircuitEval (fun q => q == [false, true])
    [BoolOracleGate.var 0, BoolOracleGate.var 1, BoolOracleGate.queryGate [0, 1]]
    (fun i : Fin 2 => decide (i.val = 0)) = false := rfl

/-- A reference to a later gate reads false, so its negation is true. -/
example : boolOracleCircuitValues (fun _ => false)
    [BoolOracleGate.notGate 1, BoolOracleGate.const false] (fun _ : Fin 0 => false) =
      [true, false] := rfl

/-- The empty circuit outputs false. -/
example : boolOracleCircuitEval (fun _ => true) ([] : List (BoolOracleGate 3)) (fun _ => true) =
    false := rfl

/-- The size counts gates and wires: `1 + 1 + 3` for two inputs and an oracle gate of fan-in
two. -/
example : boolOracleCircuitSize [BoolOracleGate.var (0 : Fin 2), BoolOracleGate.var 1,
    BoolOracleGate.queryGate [1, 0]] = 5 := rfl

/-- Every gate costs at least one, so a circuit is at most as long as its size. -/
private theorem length_le_boolOracleCircuitSize {n : ℕ} (C : List (BoolOracleGate n)) :
    C.length ≤ boolOracleCircuitSize C := by
  induction C with
  | nil => simp [boolOracleCircuitSize]
  | cons g C ih =>
    have hg : 1 ≤ g.cost := by cases g <;> simp [BoolOracleGate.cost]
    simp only [boolOracleCircuitSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- The first-bit language, true exactly on the bitstrings that start with true. -/
private def firstBit (x : List Bool) : Bool := x.headD false

/-- The first-bit language has Boolean oracle circuits of size `1`, one input gate, for every
oracle. -/
example (O : List Bool → Bool) : firstBit ∈ SIZEWithOracle O (fun _ => 1) := by
  refine ⟨1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨[BoolOracleGate.var 0], le_rfl, fun x => ?_⟩
  simp [firstBit, boolOracleCircuitEval, boolOracleCircuitValues, BoolOracleGate.value,
    List.ofFn_succ]

/-- The first-bit language has no Boolean oracle circuits of size `0`: the only such circuit is
empty and outputs false, while the language is true on the all-true input. -/
example (O : List Bool → Bool) : firstBit ∉ SIZEWithOracle O (fun _ => 0) := by
  rintro ⟨N, hN⟩
  obtain ⟨C, hsize, hC⟩ := hN (N + 1) (by omega)
  have hnil : C = [] := List.eq_nil_of_length_eq_zero
    (Nat.le_zero.mp ((length_le_boolOracleCircuitSize C).trans hsize))
  subst hnil
  have h := (hC fun _ => true).1
  simp [firstBit, List.ofFn_succ, boolOracleCircuitEval, boolOracleCircuitValues] at h

/-! ### Classes containing the language that accepts every bitstring -/

/-- A constant map is computable in polynomial time with any oracle, by a machine that makes no
query: with zero rounds it outputs `final` on the empty history. -/
private theorem isPolyTimeWithOracle_const {α β γ : Type} [BitstringEncoding α]
    [BitstringEncoding β] [BitstringEncoding γ] (O : List Bool → γ) (b : β) :
    IsPolyTimeWithOracle O (fun _ : α => b) :=
  ⟨0, 0, fun _ => [], fun _ => b, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, fun _ => by simp [evalOracle]⟩

/-- The same with an oracle answering natural numbers. -/
example (O : List Bool → ℕ) : IsPolyTimeWithOracle O (fun _ : List Bool => true) :=
  isPolyTimeWithOracle_const O true

/-- An oracle machine whose decision is constantly true outputs true, whatever it asks. -/
private theorem evalOracle_final_true (cap : ℕ) (O : List Bool → Bool) (z : List Bool)
    (fuel : ℕ) (hist : List (List Bool × Bool)) :
    evalOracle cap (fun _ => []) (fun _ => true) O z fuel hist = true := by
  induction fuel generalizing hist with
  | zero => rfl
  | succ fuel ih => simp [evalOracle, ih]

example (O : List Bool → Bool) : (fun _ : List Bool => true) ∈ PSPACEWithOracle O :=
  ⟨0, fun _ => [], fun _ => [], fun _ => true, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, Cslib.Complexity.isPolyTime_const _, fun _ => by simp⟩

example (O : List Bool → Bool) : (fun _ : List Bool => true) ∈ IPWithOracle O :=
  ⟨0, 0, 0, fun _ => [], fun _ => true, isPolyTimeWithOracle_const O _,
    isPolyTimeWithOracle_const O _, fun _ => ⟨fun _ => ⟨fun _ => [], by simp [IPGame]⟩,
      fun h => by simp at h⟩⟩

example (O : List Bool → Bool) : (fun _ : List Bool => true) ∈ MIPWithOracle O :=
  ⟨0, 0, 0, fun _ => ([], []), fun _ => true, isPolyTimeWithOracle_const O _,
    isPolyTimeWithOracle_const O _, fun _ => ⟨fun _ => ⟨fun _ => [], fun _ => [], by
      simp [MIPGame]⟩, fun h => by simp at h⟩⟩

/-- With no random bits, the constant-true predicate accepts with probability `1 > 1/2`. -/
example (O : List Bool → Bool) : (fun _ : List Bool => true) ∈ PPWithOracle O :=
  ⟨0, fun _ => true, isPolyTimeWithOracle_const O true, fun _ =>
    ⟨fun _ => by simp, fun h => by simp at h⟩⟩

example (O : List Bool → Bool) : (fun _ : List Bool => true) ∈ PPolyWithOracle O :=
  ⟨0, fun _ => [], fun _ => by simp, fun _ => true, isPolyTimeWithOracle_const O true,
    fun _ => by simp⟩

/-- Every bitstring a yes-instance and none a no-instance: the empty witness is accepted with
probability `1`. -/
example (O : List Bool → Bool) : MAPromiseWithOracle O Set.univ ∅ :=
  ⟨0, 0, fun _ => true, isPolyTimeWithOracle_const O true, fun _ _ => ⟨[], by simp, by simp⟩,
    fun _ hx => by simp at hx⟩

/-- With $p = 0$ the random strings have length $2^0 = 1$, and both are accepted:
`3 * 2 ≥ 2 * 2 ^ 1`. -/
example (O : List Bool → Bool) : (fun _ : List Bool => true) ∈ MAEXPWithOracle O :=
  ⟨0, 0, fun _ => true, isPolyTimeWithOracle_const O true, fun _ =>
    ⟨fun _ => ⟨[], by simp, by simp⟩, fun h => by simp at h⟩⟩

example (O : List Bool → Bool) : (fun _ : List Bool => true) ∈ NEXPWithOraclePolyQueries O :=
  ⟨0, 0, 0, fun _ => [], fun _ => true, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, fun _ => by simp [evalOracle_final_true]⟩

end Cslib.Complexity.Classes
