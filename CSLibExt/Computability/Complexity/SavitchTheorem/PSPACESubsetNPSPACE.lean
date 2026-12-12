/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes

/-!
# PSPACE ⊆ NPSPACE

A deterministic multi-tape machine is a nondeterministic one whose transition relation is
functional. Its computation paths are the prefixes of its unique run, so it runs in the same
space as a nondeterministic machine, and some computation path halts with output `[true]`
exactly when its run halts with output `[true]`.

## Main results

- `Cslib.Complexity.Classes.PSPACE_subset_NPSPACE`: `PSPACE ⊆ NPSPACE`.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **PSPACE ⊆ NPSPACE.** Every decision problem whose language is decided by a deterministic
multi-tape Turing machine (binary alphabet, finitely many states) that halts on every input and
visits $O(n^d)$ work-tape cells is decided in nondeterministic space $O(n^d)$, that is, belongs to
`NPSPACE`. -/
theorem PSPACE_subset_NPSPACE : PSPACE ⊆ NPSPACE := by
  intro L hL
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hL
  obtain ⟨c₁, c₂, k, State, hS, tm, hdec, hsp, -⟩ :=
    Cslib.Turing.MultiTapeTM.mem_DSPACE_iff.mp hd
  refine ⟨d, c₁, c₂, k, State, hS, tm.toMultiTapeNTM, fun x p => hsp x p, fun x => ?_⟩
  obtain ⟨u, hu, hou⟩ := hdec x
  constructor
  · intro hx
    refine ⟨_root_.Turing.MultiTapeNTM.ComputationPath.ofDeterministic tm x u, ?_, ?_⟩
    · rw [_root_.Turing.MultiTapeTM.computationPath_last_eq_runFrom]
      exact hu
    · rw [_root_.Turing.MultiTapeTM.computationPath_last_eq_runFrom]
      change (tm.runFrom (tm.initCfg x) u).output = [true]
      rw [hou]
      simp [_root_.Turing.MultiTapeTM.indicator, hx]
  · rintro ⟨p, hh, ho⟩
    rw [_root_.Turing.MultiTapeTM.computationPath_last_eq_runFrom] at hh ho
    have e1 := _root_.Turing.MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg x)
      (le_max_left p.time u) hh
    have e2 := _root_.Turing.MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg x)
      (le_max_right p.time u) hu
    have h1 : [_root_.Turing.MultiTapeTM.indicator (langOf L) x] = [true] := by
      rw [← hou, ← e2, e1, ho]
    by_contra hx
    simp [_root_.Turing.MultiTapeTM.indicator, hx] at h1

end Cslib.Complexity.Classes
