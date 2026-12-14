/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExtensiveFormGame.OffPathBehavior

open MathlibExt.GameTheory MathlibExt.GameTheory.ExtensiveFormGame

-- Changing an unused information set in a one-decision tree leaves its distribution unchanged.
example (β γ : Bool → PMF Bool) (h : β false = γ false) :
    let t : ExtensiveFormGame Unit (fun _ => Bool) (fun _ _ => Bool) :=
      .decision () false fun _ => .terminal (fun _ => 0)
    t.behaviorDistribution (fun _ => β) = t.behaviorDistribution (fun _ => γ) := by
  dsimp only
  apply behaviorDistribution_eq_of_agree_ownPossible (i := ()) (σ := fun _ => β) (β := β) (γ := γ)
  intro label hl
  obtain ⟨_, occ, _⟩ := hl
  cases occ with
  | here => exact h
  | decision _ inner => cases inner
