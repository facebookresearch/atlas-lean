/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TransitiveAutomatonCentralizerFibers
public meta import CSLibExt.Computability.Automata.TransitiveAutomatonCentralizerFibers

open LetterSym
example : Commutes (fun x (_ : Unit) => !x) (!·) := by intro x a; rfl
example : ¬Commutes (fun x (_ : Unit) => !x) (fun _ => false) := by
  intro h; exact Bool.false_ne_true (h true ())
