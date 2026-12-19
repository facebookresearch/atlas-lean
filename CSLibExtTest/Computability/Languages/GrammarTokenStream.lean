/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.GrammarTokenStream
public meta import CSLibExt.Computability.Languages.GrammarTokenStream

open GrammarTokens
#guard code (1,0) == [false,true,false]
#guard code (2,1) == [false,false,true,true,false]
#guard parse 2 (code (1,0) ++ code (2,1)) == some [(1,0),(2,1)]
#guard parse 1 (code (1,0) ++ code (2,1)) == none
#guard readOne [false,false,false,true,false] == none
#guard readOne [true,true] == none
example (v : List (Fin 3 × Nat)) : parse v.length (v.flatMap code) = some v :=
  (parse_iff _ _ _).2 ⟨rfl,Nat.le_refl _⟩
