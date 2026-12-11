/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.MultiTape.ReadableCoreCode

/-! # Boundary cases for the readable configuration encoding -/

open Turing Turing.MultiTapeNTM

namespace CSLibExtTest.ReadableCoreCode

-- With no work tapes even a machine that writes output forever has space zero.
private def free : MultiTapeNTM 0 Bool Unit := ⟨(), fun _ _ _ _ => True⟩
private abbrev x := [true]
private abbrev start := free.initCfg x
private def action (d : SignType) : Action 0 Bool Unit := ⟨d, Fin.elim0, some true, some ()⟩
private def first : free.ComputationPath x := ⟨RelSeries.singleton _ start, rfl⟩
private def nextPath (d : SignType) : free.ComputationPath x :=
  ⟨first.toRunPath.snoc ((action d).apply start) (show free.Step start _ from ⟨_, trivial, rfl⟩),
    by simp [first, start]⟩

example : ((action 0).apply start).core = start.core ∧
    ((action 0).apply start).output ≠ start.output := by
  constructor
  · refine Prod.ext (by decide) ?_
    apply Storage.ext
    · rfl
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  · decide

example : (Set.range fun p : free.ComputationPath x => p.last.core).encard ≤ 6 := by
  exact encard_reachableCores_le (runsInSpace_zero_tapes (ntm := free) (input := x) (s := 0))

-- The input-head position cannot be dropped from the binary code.
example : let enc := reachableCoreCode (runsInSpace_zero_tapes (ntm := free) (input := x) (s := 0))
    enc ⟨first.last.core, first, rfl⟩ ≠ enc ⟨(nextPath (-1)).last.core, nextPath (-1), rfl⟩ := by
  intro enc he
  have hh := congrArg (fun v => (Subtype.val v).1.val) (enc.injective he)
  exact (by decide : (1 : ℕ) ≠ 0) hh

example (p : free.ComputationPath x) :
    ∃ q : free.ComputationPath x, q.last.core = p.last.core ∧ q.time < 6 :=
  exists_short_path_same_core (runsInSpace_zero_tapes free x 0) p

-- The exact bit width covers rounding and the two input boundaries even below log-space.
example : readableCoreBits 0 1 2 0 0 = 2 := by decide
example : readableCoreBits 7 3 1 2 3 = 21 := by decide

end CSLibExtTest.ReadableCoreCode
