/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Max
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Classes
public import WantedExt.Complexity.KeyTheorems.DinurGapAmplificationWanted

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.AssignmentTester

open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification

/-- A Boolean circuit over the NOT/AND/OR basis, with an explicit output gate. -/
structure BooleanCircuit where
  inputCount : ℕ
  gates : List (ACGate inputCount)
  wellFormed : WellFormedCircuit gates
  modFree : IsModFree gates
  output : Fin gates.length

/-- Encode the input count, gate list and output index using the canonical bitstring encoding.
The mod-free condition ensures that `acGateToPair` retains each gate's semantics. -/
def circuitEncode (Φ : BooleanCircuit) : List Bool :=
  bitEncode (Φ.inputCount, Φ.gates.map acGateToPair, Φ.output.val)

/-- Satisfying input assignments, read at the designated output of `circuitEval`. -/
def satisfyingAssignments (Φ : BooleanCircuit) : Set (Fin Φ.inputCount → Bool) :=
  {a | (circuitEval Φ.gates a).getD Φ.output.val false = true}

open Classical in
/-- Minimum relative Hamming distance to `S`, with distance to the empty set equal to `1`.
On an empty variable domain, the distance to its unique assignment is `0`. -/
noncomputable def relativeDistance (n : ℕ) (a : Fin n → Bool)
    (S : Set (Fin n → Bool)) : ℝ :=
  let distances := (Finset.univ.filter fun c : Fin n → Bool => c ∈ S).image
    (fun c => if n = 0 then (0 : ℝ) else (hammingDist a c : ℝ) / (n : ℝ))
  if h : distances.Nonempty then distances.min' h else 1

/-- Auxiliary vertices are those beyond the initial segment of original input variables. -/
abbrev AuxiliaryAssignment (n : ℕ) (I : CSPInstance) :=
  {v : Fin I.1 // n ≤ v.val} → Fin I.2.1

/-- Extend the Boolean input assignment by an assignment to the auxiliary vertices. -/
def extendAssignment (n : ℕ) (I : CSPInstance) (boolean : Bool → Fin I.2.1)
    (a : Fin n → Bool) (b : AuxiliaryAssignment n I) : Fin I.1 → Fin I.2.1 :=
  fun v => if h : v.val < n then boolean (a ⟨v.val, h⟩)
    else b ⟨v, Nat.le_of_not_gt h⟩

/-- Assignment-specific violated-constraint fraction. Each list entry represents one
undirected edge with a chosen endpoint order; its allowed pairs use that order. Parallel edges
are counted with multiplicity, and no reverse copy is added. An empty list has fraction `0`. -/
noncomputable def violationFraction (I : CSPInstance)
    (σ : Fin I.1 → Fin I.2.1) : ℝ :=
  1 - (cspVal I σ : ℝ)

/-- **Assignment testers.** The missing predicate characterizes algorithms `P` that test
Boolean circuit assignments with the fixed alphabet `Fin q`, distinct Boolean labels
`boolean false` and `boolean true`, and positive rejection parameter `ε`.

For each circuit `Φ`, `P Φ` is a well-formed binary constraint graph over this same alphabet,
whose original variables form the initial segment `Fin Φ.inputCount`. Every satisfying input
assignment has an auxiliary extension violating no constraints. For every nonsatisfying
input assignment, every auxiliary extension violates at least
`ε * relativeDistance Φ.inputCount a (satisfyingAssignments Φ)` of the constraints.
The graph depends only on the circuit. Computability is expressed by `TM2Computable` under
the displayed finite encodings, with no running-time bound.

Circuits use the standard NOT/AND/OR basis (including constants and arbitrary finite fan-in)
and an explicit output gate. Edges use the single-orientation list convention of
`violationFraction`. The empty satisfying set has relative distance `1`; an empty variable
domain has distance `0` to its unique assignment; an empty constraint list has zero violations.

Source: I. Dinur, "The PCP theorem by gap amplification", Journal of the ACM 54(3), 2007,
Definitions 1.2 and 2.2; preprint ECCC TR05-046. Lemma 1.8 and Section 5 explain how applying
assignment testers to constant-size circuits reduces the alphabet by composition. -/
def_wanted assignment_tester (q : ℕ) (boolean : Bool ↪ Fin q) (ε : ℝ) :
    {isTester : (BooleanCircuit → CSPInstance) → Prop //
      ∀ P, isTester P ↔
        0 < ε ∧
        Nonempty (Turing.TM2Computable circuitEncode (bitEncode (α := CSPInstance)) P) ∧
        ∀ Φ : BooleanCircuit,
          CSPWellFormed (P Φ) ∧
          ∃ hq : (P Φ).2.1 = q, Φ.inputCount ≤ (P Φ).1 ∧
            ∀ a : Fin Φ.inputCount → Bool,
              (a ∈ satisfyingAssignments Φ →
                ∃ b : AuxiliaryAssignment Φ.inputCount (P Φ),
                  violationFraction (P Φ)
                    (extendAssignment Φ.inputCount (P Φ)
                      (fun x => Fin.cast hq.symm (boolean x)) a b) = 0) ∧
              (a ∉ satisfyingAssignments Φ →
                ∀ b : AuxiliaryAssignment Φ.inputCount (P Φ),
                  ε * relativeDistance Φ.inputCount a (satisfyingAssignments Φ) ≤
                    violationFraction (P Φ)
                      (extendAssignment Φ.inputCount (P Φ)
                        (fun x => Fin.cast hq.symm (boolean x)) a b))}

end MetaMathlibExt.Complexity.AssignmentTester
