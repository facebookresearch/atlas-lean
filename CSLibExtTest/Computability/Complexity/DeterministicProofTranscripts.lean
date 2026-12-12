/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DeterministicProofTranscripts
meta import CSLibExt.Computability.Complexity.DeterministicProofTranscripts

open Cslib.Complexity.DeterministicInteraction Turing

-- The second public question depends on the first answer. The input head does not move.
private def adaptive : Dialogue 0 1 1 Bool where
  start := false
  accept := id
  send s h _ := if s then false else h.inputSymbol.getD false
  transition _ _ a := some ⟨0, Fin.elim0, none, some (a 0)⟩

private def block (q a : Bool) := Fin.append (n := 1) (m := 1) (fun _ ↦ q) (fun _ ↦ a)

-- Same prover answers, same final accepting state if questions were merely trusted. The checker
-- must reject the second transcript: the second logged question was not sent by this verifier.
#guard (adaptive.checker.check (.init false [true]) [block true true, block false true],
  adaptive.checker.check (.init false [true]) [block true true, block true true]) == (true, false)

-- An adaptive prover that accepts within t rounds yields an actual checked binary certificate
-- with the fixed-block length bound, including the boundary t = 0.
example {k q r t : ℕ} {Q : Type} {x : List Bool} (D : Dialogue k q r Q) (P : Strategy q r)
    (h : D.play t P (.init D.start x) [] = true) :
    ∃ z, D.checker.check (.init D.start x) z = true ∧ (z.flatMap List.ofFn).length = (q + r) * t := by
  obtain ⟨z, _, hz, hbits⟩ := (D.exists_checked_transcript_iff t _ []).1 ⟨P, h⟩
  exact ⟨z, hz, hbits⟩

-- Zero-round verification still inspects the state rather than unconditionally accepting.
#guard (adaptive.play 0 (fun _ _ _ _ ↦ true) (.init false [true]) [],
  adaptive.checker.check (.init false [true]) []) == (false, false)
