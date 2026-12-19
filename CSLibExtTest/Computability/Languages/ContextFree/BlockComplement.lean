/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.BlockComplement
meta import CSLibExt.Computability.Languages.ContextFree.BlockComplement

/-! # The three branches, and two words no start derivation can generate -/

open Cslib.Language.BlockComplement Symbol

#guard counts [] == some (0,0)
#guard counts [false,true,true] == some (1,2)
#guard counts [false,false,true] == some (2,1)
#guard counts [false,true,false,true] == none

example : grammar.Derives [nonterminal Var.moreOnes] ([false,true,true].map terminal) :=
  (variables_exact ..).mpr ⟨1,2,rfl,by decide⟩
example : grammar.Derives [nonterminal Var.descent] ([false,true,false,true].map terminal) :=
  (variables_exact ..).mpr ⟨[false],[true],rfl⟩
example : ¬grammar.Derives [nonterminal Var.moreZeros] ([false,true,true].map terminal) := by
  rw [variables_exact]; rintro ⟨m,n,eq,lt⟩; change some (1,2) = some (m,n) at eq; grind
example : [false,false,true,true] ∉ grammar.language := fun h => (language_exact _).mp h ⟨2,rfl⟩
example : [] ∉ grammar.language := fun h => (language_exact _).mp h ⟨0,rfl⟩
