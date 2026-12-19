/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Crypto.Framework.PlaintextIntegrity
import Batteries.Tactic.Lint

/-! # Tests for plaintext integrity -/

namespace Cslib.Crypto.FrameworkTests.PlaintextIntegrity

open Cslib.Crypto.Framework

-- Encrypt a bit with a false tag; decryption ignores the tag.
private noncomputable def tagged : SymmEncScheme Bool Unit (Bool × Bool) where
  gen := PMF.pure ()
  enc _ m := PMF.pure (m, false)
  dec _ c := some c.1

-- This variant tests decryption failure, not correctness of encryption.
private noncomputable def rejecting : SymmEncScheme Bool Unit (Bool × Bool) :=
  { tagged with dec := fun _ _ => none }

private theorem rejecting_game {R : Type} (A : CtxtForger Bool (Bool × Bool) R) :
    ptxtGame rejecting A = PMF.pure false := by
  simp only [ptxtGame, rejecting, tagged, PMF.map, Function.comp_def, PMF.bind_const]

-- No forger, even one with unrestricted oracle access and coins, wins against rejection.
example : (plaintextIntegrity (fun _ _ => True)).1 (fun _ => rejecting) := by
  apply ((plaintextIntegrity (fun _ _ => True)).2 (fun _ => rejecting)).mpr
  intro R A _
  simpa [rejecting_game] using negligibleAdv_zero

-- Query false, then return the chosen message and tag.
private noncomputable def afterQuery (m tag : Bool) : CtxtForger Bool (Bool × Bool) Unit where
  coins := PMF.pure ()
  forge _ := .liftBind false fun _ => .pure (m, tag)

-- A fresh message wins. Both the literal replay and a new encoding of the same message lose.
private theorem afterQuery_game (m tag : Bool) :
    ptxtGame tagged (afterQuery m tag) = PMF.pure m := by
  simp only [ptxtGame, tagged, afterQuery, OracleComp.evalLog, PMF.pure_bind, PMF.pure_map]
  cases m <;> rfl

-- The alternate tag gives a fresh ciphertext but not a fresh plaintext.
example : ptxtGame tagged (afterQuery false true) = PMF.pure false ∧
    ctxtGame tagged (afterQuery false true) = PMF.pure true := by
  refine ⟨afterQuery_game _ _, ?_⟩
  simp only [ctxtGame, tagged, afterQuery, OracleComp.evalLog, PMF.pure_bind, PMF.pure_map]
  rfl

-- A single query per parameter suffices to refute integrity when all forgers are admitted.
example : ¬ (plaintextIntegrity (fun _ _ => True)).1 (fun _ => tagged) := by
  intro secure
  have h := ((plaintextIntegrity (fun _ _ => True)).2 (fun _ => tagged)).mp secure
    (fun _ => Unit) (fun _ => afterQuery true false) trivial
  exact not_negligibleAdv_const (δ := 1) zero_lt_one (by simpa [afterQuery_game] using h)

-- Excluding all forgers changes the verdict even for the very same scheme.
example : (plaintextIntegrity (fun _ _ => False)).1 (fun _ => tagged) :=
  ((plaintextIntegrity (fun _ _ => False)).2 (fun _ => tagged)).mpr fun _ _ h => h.elim

end Cslib.Crypto.FrameworkTests.PlaintextIntegrity

#lint only unusedArguments in CSLibExt.Crypto.Framework.PlaintextIntegrity
#lint only unusedArguments
