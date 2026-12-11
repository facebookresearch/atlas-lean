/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SuffixNfaShortestCutBound
public meta import CSLibExt.Computability.Automata.SuffixNfaShortestCutBound

open NfaCuts
example : [true,false] ∈ ten.accepts := (optimal.1 _).2 ⟨[],rfl⟩
example : [true,false,true] ∉ ten.accepts := by
  intro h; obtain ⟨u,e⟩ := (optimal.1 _).1 h
  have z := congrArg List.getLast? e; simp at z
