/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.UniversalDecision
public meta import CSLibExt.Computability.Automata.Register.UniversalDecision

namespace Cslib.Automata.Register.UniversalDecision.PartitionBudgetTests

open Cslib.Nominal

-- Evaluate the actual cutoff, not a preselected small truncation bound.
example : partitionSizeBound 1 1 = 80 := by decide
#guard universalBound (Fin 4) 2 == 267733369792872141453037512
#guard (universalBound (Fin 10) 3).log2 == 452

-- A genuine two-register universal automaton. A single state stores every input in register 1.
private def everyWord : FinRA Unit Unit 2 :=
  ⟨{()}, {()}, [⟨(), (), .top, some 1, ()⟩]⟩

-- If the sole state is no longer accepting, the same transition system recognizes no word.
private def noWord : FinRA Unit Unit 2 := { everyWord with accept := ∅ }

#guard everyWord.decideUniversal
#guard !noWord.decideUniversal

-- The successor on a previously unmentioned atom is actually constructed.
example : everyWord.next (Config.init ()) ((), 781) =
    {⟨(), Config.update (fun _ => none) (some 1) 781⟩} := by decide

end Cslib.Automata.Register.UniversalDecision.PartitionBudgetTests
