/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ContextSafeAlphabetCoarsening
public meta import CSLibExt.Computability.Automata.ContextSafeAlphabetCoarsening

open AlphabetMerge
private def last : DFA Bool Bool := ⟨fun _ b => b,false,{true}⟩
example : ¬(∀ w : List Bool, w.map (fun _ => ()) ∈ (recode last (fun _ => false)).accepts ↔
    w ∈ last.accepts) := by intro h; have := (h [true]).2 (by exact rfl); contradiction
