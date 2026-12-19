/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.SignatureSecurity
public import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# Tests for polynomial-time signature schemes and forgers

* With no queries left, or when the transcript function halts, the signing rounds return their
  input without asking the oracle.
* A transcript function that always asks makes exactly as many queries as the budget allows; one
  that asks while its transcript is empty asks once, and the transcript records the message as
  its bits with the answer.
* A forger whose transcript functions ask once for the message `(true, false)` and then output
  the answer as a signature on `(false, true)` does so.
* Constant transcript functions give a polynomial-time forger family, so the admissible class is
  not empty.
* The scheme that accepts every signature is not one-time secure; the scheme that rejects every
  signature is secure against every query budget but is not correct.
-/

@[expose] public section

namespace Cslib.Crypto.Framework.SignatureSecurityTests

open Cslib.Crypto.Framework
open Cslib.Complexity (isPolyTime_const)

/-- A deterministic signing oracle: the signature on a two-bit message is its list of bits. -/
def echo (m : Fin 2 → Bool) : List Bool := List.ofFn m

/-- An input with unary parameter `1`, public key `[true]`, an empty tape and no queries yet. -/
def start : SigInput := ([true], [true], [], [])

/-- With no queries left, nothing is asked. -/
example (next : SigInput → Bool × List Bool) (x : SigInput) : sigRounds 2 next x 0 = .pure x :=
  rfl

/-- A halting request returns the input unchanged, transcript included. -/
example (x : SigInput) : sigRounds 2 (fun _ => (false, [true])) x 3 = .pure x := by
  simp [sigRounds]

/-- A transcript function that always asks makes exactly three queries with three left; each
request is read as its first two bits, missing bits false. -/
example : OracleComp.queries echo (sigRounds 2 (fun _ => (true, [true])) start 3) =
    [![true, false], ![true, false], ![true, false]] := by
  simp only [sigRounds]
  decide

/-- A transcript function that asks while its transcript is empty asks once, even with five
queries left, and the final transcript records the queried bits with the answer. -/
example : OracleComp.run echo
    (sigRounds 2 (fun x => (x.2.2.2.isEmpty, [false, true, true])) start 5) =
      ([true], [true], [], [([false, true], [false, true])]) := by
  simp only [sigRounds]
  decide

/-- Ask for `(true, false)`, then output the answer as a signature on `(false, true)`. -/
def askThenForge : SigInput → Bool × List Bool := fun x => (x.2.2.2.isEmpty, [true, false])

/-- Forge on `(false, true)` with the signature received for the first query. -/
def forgeWithAnswer : SigInput → List Bool × List Bool :=
  fun x => ([false, true], (x.2.2.2.head?.map Prod.snd).getD [])

/-- Against any oracle `O`, the forger asks for the message read from `[true, false]` and
outputs, on the message read from `[false, true]`, the answer it received. -/
example (O : (Fin ((Polynomial.C 2).eval 1) → Bool) → List Bool) (pk r : List Bool) :
    OracleComp.run O
        ((bitSigForger (Polynomial.C 2) 0 1 askThenForge forgeWithAnswer 1).forge pk r) =
      (fun i => [false, true].getD i.val false, O fun i => [true, false].getD i.val false) := by
  simp only [bitSigForger, OracleComp.run_bind, Polynomial.eval_one, sigRounds, askThenForge]
  rfl

/-- Constant transcript functions give a polynomial-time forger family. -/
example (ℓ q : Polynomial ℕ) :
    IsPolyTimeSigForger ℓ q (bitSigForger ℓ 0 q (fun _ => (false, [])) fun _ => ([], [])) :=
  ⟨0, _, _, isPolyTime_const _, isPolyTime_const _, rfl⟩

/-- The scheme with empty keys and signatures whose verification accepts everything. -/
noncomputable def acceptAll (n : ℕ) :=
  bitSigScheme 0 0 0 (fun _ => (([] : List Bool), ([] : List Bool))) (fun _ => [])
    (fun _ => true) n

/-- The scheme with empty keys and signatures whose verification rejects everything. -/
noncomputable def rejectAll (n : ℕ) :=
  bitSigScheme 0 0 0 (fun _ => (([] : List Bool), ([] : List Bool))) (fun _ => [])
    (fun _ => false) n

/-- A forger that asks nothing and outputs the empty signature wins against `acceptAll`. -/
example : ¬ PolyTimeSigSecure 0 acceptAll 1 := by
  intro h
  have hA : IsPolyTimeSigForger 0 1
      (bitSigForger 0 0 1 (fun _ => (false, [])) fun _ => ([], [])) :=
    ⟨0, _, _, isPolyTime_const _, isPolyTime_const _, rfl⟩
  have hwin : ∀ n, sigAdvantage (acceptAll n)
      (bitSigForger 0 0 1 (fun _ => (false, [])) (fun _ => ([], [])) n) = 1 := by
    intro n
    simp [sigAdvantage, sigGame, acceptAll, bitSigScheme, bitSigForger, sigRounds,
      PMF.pure_map, PMF.bind_const]
  exact not_negligibleAdv_const one_pos ((h _ hA).mono fun n => (hwin n).ge)

/-- Every forger loses against `rejectAll`, whatever its query budget. -/
example (q : Polynomial ℕ) : PolyTimeSigSecure 0 rejectAll q := by
  intro A _
  refine negligibleAdv_zero.mono fun n => ?_
  have hmap : ∀ {α : Type} (p : PMF α), p.map (fun _ => false) = PMF.pure false :=
    fun p => PMF.map_const p false
  simp [sigAdvantage, sigGame, rejectAll, bitSigScheme, hmap, PMF.bind_const]

/-- `rejectAll` is not correct: its honest signatures do not verify. -/
example (n : ℕ) : ¬ (rejectAll n).Correct := by
  intro h
  have hgen : (([] : List Bool), ([] : List Bool)) ∈ (rejectAll n).gen.support :=
    (PMF.mem_support_map_iff _ _ _).mpr
      ⟨fun _ => false, by simp [PMF.mem_support_iff], rfl⟩
  have hsign : ([] : List Bool) ∈ ((rejectAll n).sign [] fun _ => false).support :=
    (PMF.mem_support_map_iff _ _ _).mpr
      ⟨fun _ => false, by simp [PMF.mem_support_iff], rfl⟩
  simpa [rejectAll, bitSigScheme] using h _ hgen (fun _ => false) _ hsign

end Cslib.Crypto.Framework.SignatureSecurityTests
