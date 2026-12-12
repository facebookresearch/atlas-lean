/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.DelayedTapeSignalSourceFibers
public meta import CSLibExt.Computability.Machines.DelayedTapeSignalSourceFibers

open TapeWave
example : Fits (H:=2) (fun i : Fin 2 => i.val) (fun i => if i.val=0 then some 0 else none) := by
  constructor
  · intro i j t e; dsimp at e; split_ifs at e with h
    · simp only [Option.some.injEq] at e; subst t; simp [Nat.dist,h]
  · intro i; exact ⟨0,0,by decide,by simp [Nat.dist]⟩
