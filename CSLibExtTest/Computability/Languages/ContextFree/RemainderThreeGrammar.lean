/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.RemainderThreeGrammar
public meta import CSLibExt.Computability.Languages.ContextFree.RemainderThreeGrammar

open RemainderThree
#guard grammar.rules.card == 7
example : ([] : List Bool) ∈ grammar.language := (membership _).2 (by decide)
example : [false,true,true] ∈ grammar.language := (membership _).2 (by decide)
example : [true,true,false] ∈ grammar.language := (membership _).2 (by decide)
example : [false,true,false] ∉ grammar.language := by rw [membership]; decide
