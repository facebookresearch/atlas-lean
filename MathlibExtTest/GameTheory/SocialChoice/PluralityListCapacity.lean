/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PluralityListCapacity
import Mathlib.Tactic

open MathlibExt.GameTheory.PluralityListCapacity Finset

example (L : Fin 2 → Finset Bool) (h : ∀ i, L i={true}) :
    ¬ ∃ f : Fin 2 → Bool, (∀ i, f i ∈ L i) ∧ ∀ c, (univ.filter (fun i => f i=c)).card ≤ 1 := by
  rintro ⟨f, allowed, wins⟩
  have forces i : f i=true := by simpa only [h, mem_singleton] using allowed i
  have excess := wins true; simp [forces] at excess
