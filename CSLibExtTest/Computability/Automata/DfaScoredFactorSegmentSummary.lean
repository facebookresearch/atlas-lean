/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaScoredFactorSegmentSummary
public meta import CSLibExt.Computability.Automata.DfaScoredFactorSegmentSummary

open FactorJoin
private def M : DFA Unit Unit := ⟨fun _ _ => (),(),Set.univ⟩
example : summary M [((),-5),((),7)] true true () () 7 :=
  ⟨[((),-5)],[((),7)],[],rfl,Or.inl rfl,Or.inl rfl,rfl,by decide⟩
example : join (summary M [((),-9),((),2)]) (summary M [((),3),((),-7)]) true true () () 5 := by
  apply Or.inr; apply Or.inr; exact ⟨(),2,3,⟨[((),-9)],[((),2)],[],rfl,Or.inl rfl,
    Or.inr rfl,rfl,by decide⟩,⟨[],[((),3)],[((),-7)],rfl,Or.inr rfl,Or.inl rfl,rfl,by decide⟩,
    by decide⟩
