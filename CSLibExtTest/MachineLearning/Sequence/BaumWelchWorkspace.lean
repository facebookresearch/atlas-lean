/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sequence.BaumWelchWorkspace
meta import CSLibExt.MachineLearning.Sequence.BaumWelchWorkspace

/-! # Executable fixtures for two-bank Baum–Welch forward counts and workspace -/

namespace CSLibExtTest.MachineLearning.Sequence.BaumWelchWorkspace

open Cslib.MachineLearning.Sequence.HiddenMarkov
open CSLibExt.MachineLearning.Sequence.BaumWelchWorkspace

private def hmm : HMM (Fin 2) (Fin 2) ℚ where
  init i := if i = 0 then 1 else 0
  trans i j := if i = 0 then 1 / 2 else if j = 1 then 1 else 0
  emit i o := if i = 0 then (if o = 0 then 2 / 3 else 1 / 3)
    else if o = 0 then 1 / 4 else 3 / 4

private def obs (t : ℕ) : Fin 2 := if t = 1 then 1 else 0

private def tags (p : Fin 7) : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) :=
  if p = 0 then .inl (0, 1)
  else if p = 1 then .inl (0, 0)
  else if p = 2 then .inl (1, 1)
  else if p = 3 then .inr (0, 0)
  else if p = 4 then .inr (0, 1)
  else if p = 5 then .inr (1, 0)
  else .inr (1, 1)

-- One symbol: only the forward column and the one matching emission can be nonzero.
#guard (run hmm obs tags 0).bank.forward.toArray == #[2 / 3, 0]
#guard (run hmm obs tags 0).bank.counts.toArray ==
  #[0, 0, 0, 0, 0, 0, 2 / 3, 0, 0, 0, 0, 0, 0, 0]

-- The only nonzero paths after two symbols are 00 (1/9) and 01 (1/4). In particular,
-- the 0 → 1 injection needs the old 2/3, while emission (1,1) needs the new 1/4.
#guard (run hmm obs tags 1).bank.forward.toArray == #[1 / 9, 1 / 4]
#guard (run hmm obs tags 1).bank.counts.toArray ==
  #[0, 1 / 4, 1 / 9, 0, 0, 0, 1 / 9, 1 / 4, 1 / 9, 0, 0, 0, 0, 1 / 4]

-- The nonzero paths after three symbols are 000, 001 and 011 with weights
-- 1/27, 1/72 and 1/16. Both self-loops and both observed symbols contribute.
#guard (run hmm obs tags 2).bank.forward.toArray == #[1 / 27, 11 / 144]
#guard (run hmm obs tags 2).bank.counts.toArray ==
  #[0, 11 / 144, 2 / 27, 1 / 72, 0, 1 / 16, 2 / 27, 11 / 144, 1 / 27, 1 / 72,
    0, 11 / 144, 0, 1 / 16]

-- Reads and writes come from the actual instructions. In this fixture each later slice
-- reads 32 propagation cells, three transition injections and two emission injections.
#guard (run hmm obs tags 0).meter == ⟨4, 2, 2, 16, 1, 54⟩
#guard (run hmm obs tags 1).meter == ⟨4, 2, 39, 32, 2, 54⟩
#guard (run hmm obs tags 2).meter == ⟨4, 2, 76, 48, 3, 54⟩
#guard (run hmm obs tags 0).secondBank && !(run hmm obs tags 1).secondBank &&
  (run hmm obs tags 2).secondBank

private def impossible : HMM (Fin 2) (Fin 2) ℚ := { hmm with emit := fun _ _ => 0 }

-- Zero likelihood is a normal input to the unnormalized sweep. A longer execution does
-- not allocate any extra bank or grow the measured workspace.
#guard (run impossible obs tags 128).bank.counts.toArray == Array.replicate 14 0
#guard (run impossible obs tags 128).bank.forward.toArray == #[0, 0]
#guard (run impossible obs tags 128).meter == ⟨4, 2, 4738, 2064, 129, 54⟩

private def noTags : Fin 0 → (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) := Fin.elim0

#guard (run hmm obs noTags 2).bank.forward.toArray == #[1 / 27, 11 / 144]
#guard (run hmm obs noTags 2).bank.counts.toArray == #[]
#guard (run hmm obs noTags 2).meter == ⟨4, 2, 8, 6, 3, 26⟩

private def empty : HMM (Fin 0) (Fin 2) ℚ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

#guard (run empty obs (k := 0) Fin.elim0 3).meter == ⟨4, 2, 0, 0, 4, 22⟩

end CSLibExtTest.MachineLearning.Sequence.BaumWelchWorkspace
