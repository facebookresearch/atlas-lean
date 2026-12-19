/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.PHSubsetPSPACE
import CSLibExt.Computability.Complexity.SpaceInclusions
import MathlibExt.Computability.TuringMachine.Program

open Cslib.Complexity.Classes
open MetaMathlibExt BitstringEncoding ComplexityTheory TM2Program
open Turing

namespace MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACE.Tests

private abbrev VerifierInput := List Bool × List (List Bool)

/- A machine that empties its input stack and outputs the constant `b`. -/
private def constantMachine (b : Bool) : FinTM2 where
  K := Unit
  Γ _ := Bool
  k₀ := ()
  k₁ := ()
  Λ := Unit
  σ := Bool
  main := ()
  initialState := false
  m _ := .pop () (fun _ a => a.isSome) <|
    .branch id (.goto fun _ => ()) (.push () (fun _ => b) .halt)

private theorem constant_run (b : Bool) (bs : List Bool) (v : Bool) :
    Run (constantMachine b).m (bs.length + 1)
      ⟨some (), v, fun _ => bs⟩ ⟨none, false, fun _ => [b]⟩ := by
  induction bs generalizing v with
  | nil => exact Run.single rfl
  | cons a bs ih =>
    exact (ih true).head (c := ⟨some (), v, fun _ => a :: bs⟩) rfl

/- Constant verifiers run in polynomial time. -/
private theorem isPolyTime_constant (b : Bool) : IsPolyTime (fun _ : VerifierInput => b) := by
  refine ⟨{
    tm := constantMachine b
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun input => ⟨⟨(bitEncode input).length + 1, ?_⟩, ?_⟩ }⟩
  · change Run (constantMachine b).m _ (initList (constantMachine b) ((bitEncode input).map id))
      (haltList (constantMachine b) ([b].map id))
    erw [List.map_id, List.map_id]
    exact constant_run b (bitEncode input) false
  · change (bitEncode input).length + 1 ≤
      (Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode input).length
    simp

/-- Every level of the hierarchy is in polynomial space. -/
theorem sigmaK_subset_pspace (k : ℕ) : SigmaK k ⊆ PSPACE :=
  fun _ h => ph_subset_pspace (Set.mem_iUnion.mpr ⟨k, h⟩)

/-- Combined with `PSPACE ⊆ EXP`, the hierarchy is in exponential time. -/
theorem ph_subset_exp : PH ⊆ EXP :=
  fun _ h => PSPACESubsetEXP.pspace_subset_exp (ph_subset_pspace h)

/-- A `Σ₀` language: membership is decided by the verifier on the empty witness list. The two
truth values give the empty and the full language. -/
example (b : Bool) : (fun _ : List Bool => b) ∈ PSPACE := by
  apply sigmaK_subset_pspace 0
  exact ⟨0, fun _ => b, isPolyTime_constant b, fun _ => Iff.rfl⟩

/-- A `Σ₂` language with alternating witnesses of length at most `|x| + 1`: the existential
witness can be empty and every universal witness is accepted. -/
example : (fun _ : List Bool => true) ∈ PSPACE := by
  apply sigmaK_subset_pspace 2
  refine ⟨Polynomial.X + 1, fun _ => true, isPolyTime_constant true, fun x => ?_⟩
  simp only [AltQuant, true_iff]
  exact ⟨[], Nat.zero_le _, fun _ _ => trivial⟩

/-- A `Σ₁` language where no witness is accepted: the verifier rejects everything, so the
existential quantifier fails and the language is empty. -/
example : (fun _ : List Bool => false) ∈ PSPACE := by
  apply sigmaK_subset_pspace 1
  refine ⟨Polynomial.X, fun _ => false, isPolyTime_constant false, fun x => ?_⟩
  simp [AltQuant]

/-- The multi-tape form of the conclusion: the language of a `Σ₃` problem has a polynomial-space
deterministic multi-tape decider. -/
example : langOf (fun _ : List Bool => true) ∈ Cslib.Turing.MultiTapeTM.Classes.PSPACE := by
  refine ph_subset_pspace (Set.mem_iUnion.mpr ⟨3, ?_⟩)
  refine ⟨1, fun _ => true, isPolyTime_constant true, fun x => ?_⟩
  simp only [AltQuant, true_iff]
  exact ⟨[], Nat.zero_le _, fun _ _ => ⟨[], Nat.zero_le _, trivial⟩⟩

/-- The hierarchy members above are also in exponential time. -/
example : (fun _ : List Bool => true) ∈ EXP := by
  apply ph_subset_exp
  refine Set.mem_iUnion.mpr ⟨0, 0, fun _ => true, isPolyTime_constant true, fun _ => Iff.rfl⟩

end MetaMathlibExt.Complexity.KeyTheorems.PHSubsetPSPACE.Tests
