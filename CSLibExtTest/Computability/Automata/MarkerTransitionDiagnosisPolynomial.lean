/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.MarkerTransitionDiagnosisPolynomial
public meta import CSLibExt.Computability.Automata.MarkerTransitionDiagnosisPolynomial

open MarkerFit
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
private instance : DecidablePred (· ∈ m.accept) := fun q => inferInstanceAs (Decidable (q=true))
private def xs : List (List Bool × List Bool × Bool) := [([],[],true),([],[],false)]
#guard cost m xs false true == 1
#guard cost m xs true false == 0
example : (inventory m xs).coeff 1=4 := (diagnosis m xs).1 1 |>.trans (by decide)
