/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.FunctionalEncryption

/-!
# Tests for functional-encryption semantic security

A toy scheme makes the empty identifier reveal nothing and the other identifier reveal the message.
The test adversary requests the revealing key and then submits distinct challenge messages. Its
transcript is inadmissible, so the experiment returns `false` for either challenge bit.
-/

namespace Cslib.Crypto.PublicKey.FunctionalEncryptionTests

open Cslib.Crypto.Framework

private def functionality (k m : Bool) : Bool := k && m

private noncomputable def toy :
    FunctionalEncryption Bool Bool Bool Unit Unit Bool Bool functionality where
  emptyKey := false
  setup := PMF.pure ((), ())
  keygen _ k := PMF.pure k
  enc _ m := PMF.pure m
  dec k c := functionality k c
  correct := by
    intro kp hkp k m sk hsk c hc
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hkp hsk hc
    simp_all [functionality]

private noncomputable def inadmissibleAdversary :
    FunctionalEncryption.Adversary Bool Bool Unit Bool Bool Unit where
  State := Unit
  coins := PMF.pure ()
  choose _ _ _ := .liftBind true fun _ => .pure (false, true, ())
  guess _ _ _ _ _ := .pure true

example (b : Bool) : toy.semanticExp inadmissibleAdversary b = PMF.pure false := by
  simp only [FunctionalEncryption.semanticExp, toy, PMF.pure_bind, inadmissibleAdversary]
  change (OracleComp.evalLog (fun k => PMF.pure k)
    (.liftBind true fun _ => .pure (false, true, ()))).bind _ = _
  rw [OracleComp.evalLog_liftBind]
  simp [FunctionalEncryption.Admissible, functionality, PMF.pure_map]

private noncomputable def distinguishingAdversary :
    FunctionalEncryption.Adversary Bool Bool Unit Bool Bool Unit where
  State := Unit
  coins := PMF.pure ()
  choose _ _ _ := .pure (false, true, ())
  guess _ _ c _ _ := .pure c

example (b : Bool) : toy.semanticExp distinguishingAdversary b = PMF.pure b := by
  simp [FunctionalEncryption.semanticExp, FunctionalEncryption.Admissible,
    distinguishingAdversary, toy, functionality, PMF.pure_map]

end Cslib.Crypto.PublicKey.FunctionalEncryptionTests
