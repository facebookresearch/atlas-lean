/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackRFVerifierSemantics

/-!
# Run the complete RF verifier on the two original bitstrings

The outer machine uses exactly the original raw instance and witness words.
Each malformed product rejects; otherwise the bounded verified program
accepts exactly the Boolean certificate checker, with no extra witness
condition or restriction on the encoded trees.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The canonical input words are placed in slots 0 and 1, before any parsing.
noncomputable def stackRawAuditVerifier (k : Fin 171 ↪ K) : Program K Bool :=
  bind (rfHeaderMachine (rfHeaderPhaseSlots k)) fun _ => stackRFLocalVerifier k

-- Compose the raw linear header budget and the budget on its bounded output fields.
def rawAuditVerifierCost (B : ℕ) : ℕ := 500000 * (B + 1) + rfLocalVerifierCost (8192 * B)

private theorem rawAuditCheck_from_payloads (x w : List Bool) :
    rawAuditCheck x w = rfDecodedAuditCheck
      ((parseRFHeaderPayloads x w).bind RFHeaderPayloads.decode) := by
  rw [parseRFHeaderPayloads_decode]
  unfold rawAuditCheck rfDecodedAuditCheck
  cases bitDecode (α := Instance) x with
  | none => rfl
  | some i =>
    cases bitDecode (α := RawDistanceAudit) w with
    | none => rfl
    | some d => cases d; rfl

/-- **Actual bounded full RF verifier run, on every raw instance and witness pair.**

Source: derived here. -/
theorem stackRawAuditVerifier_run (k : Fin 171 ↪ K) (x w : List Bool) :
    (stackRawAuditVerifier k).Runs (rawAuditVerifierCost (x.length + w.length))
      (update (update (fun _ => []) (k 0) x) (k 1) w)
      (fun ans _ => ans.getD false = rawAuditCheck x w) := by
  let h := rfHeaderPhaseSlots k
  let S : Store K := update (update (fun _ => []) (k 0) x) (k 1) w
  let B := x.length + w.length
  let P := rfHeaderMachine h
  let Q := stackRFLocalVerifier k
  let A := 500000 * (B + 1)
  let C := rfLocalVerifierCost (8192 * B)
  obtain ⟨hP, hBound⟩ := rfHeaderMachine_exact h x w
  change Works P A S ((parseRFHeaderPayloads x w).map fun a => ((), rfUnpackedStore h a)) at hP
  change (bind P (fun _ => Q)).Runs (A + C) S _
  rw [rawAuditCheck_from_payloads]
  cases hx : parseRFHeaderPayloads x w with
  | none =>
    rw [hx, Option.map_none] at hP
    have H := bind_none (q := fun _ : Unit => Q) hP
    exact runs_of_failure (H.mono (Nat.le_add_right _ _)) (fun _ => rfl)
  | some a =>
    rw [hx, Option.map_some] at hP
    let T := rfUnpackedStore h a
    have he (i : Fin 171) (hi : 16 ≤ i.val) : T (k i) = [] := by
      apply rfUnpackedStore_outside
      intro j hE
      have hh := congrArg (fun n : Fin 171 => n.val) (k.injective hE)
      change i.val = j.val at hh
      have := j.isLt
      omega
    have hQ := stackRFLocalVerifier_run k T (8192 * B) he (hBound a hx)
    have hPost := rfLocalAuditResult_eq_decoded k a
    have H : Q.Runs C T (fun ans _ => ans.getD false = rfDecodedAuditCheck a.decode) := by
      refine hQ.weaken le_rfl ?_
      intro ans U hAns
      change ans = rfLocalAuditResult k T at hAns
      rw [hAns]
      exact hPost
    exact bind_some_runs (q := fun _ : Unit => Q) hP H

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
