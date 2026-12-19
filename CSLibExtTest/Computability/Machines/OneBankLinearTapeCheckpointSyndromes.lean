/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OneBankLinearTapeCheckpointSyndromes
public meta import CSLibExt.Computability.Machines.OneBankLinearTapeCheckpointSyndromes

import Mathlib.Tactic
open TapeSyndromes

example (n : ℕ) (x : Fin n → ZMod 2) : mixed (AddMonoidHom.id _) n x = x := by
  funext i; simp [mixed]

example : ∃ T : (Fin 6 → ZMod 2) ≃+ (Fin 6 → ZMod 2),
    (∀ t ≤ 6, Function.Injective (fun x => (mixed T.toAddMonoidHom t x, ∑ i, x i))) ∧
    ∀ S : Finset (Fin 6), (∀ t ≤ 6, Function.Injective
      (fun x => (mixed T.toAddMonoidHom t x, fun i : S => x i.val))) → 3 ≤ S.card := rawGap 3
