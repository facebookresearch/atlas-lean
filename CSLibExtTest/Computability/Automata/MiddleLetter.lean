/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.MiddleLetter
meta import CSLibExt.Computability.Automata.MiddleLetter

/-! # Physical moves, early halting, endmarker loops and accepting-path counts -/

open Cslib.Automata.MiddleLetter

#guard successors ⟨false,[true,false],[false]⟩ ==
  [⟨false,[false],[true,false]⟩,⟨true,[false],[false]⟩]
-- An empty counter with input left pops bottom without consuming the current letter.
#guard successors ⟨true,[false],[false]⟩ == [⟨true,[false],[]⟩]
#guard successors ⟨true,[false],[]⟩ == []
#guard successors ⟨true,[],[true,false]⟩ == [⟨true,[],[true,false]⟩]
#guard successors ⟨false,[],[false]⟩ == [⟨false,[],[false]⟩]
#guard acceptingRuns [] 1 == 0
#guard acceptingRuns [true] 2 == 1
#guard acceptingRuns [true,true] 3 == 0
#guard acceptingRuns [true,true,true,true,true] 5 == 0
#guard acceptingRuns [true,true,true,true,true] 6 == 1
#guard acceptingRuns [true,true,true,true,true] 7 == 0
#guard acceptingRuns [true,true,false,true,true] 6 == 0
