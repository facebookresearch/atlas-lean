/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.TallCacheAssumptions
import Mathlib.Tactic.NormNum

/-! # Pointwise tall-cache boundaries and uniform trace costs -/

namespace Cslib.Algorithms.Lean.IdealCache.Tests

open Cslib.Algorithms.Lean.OfflineCaching

private abbrev tall := tallCacheAssumptions.{0}

private def cache : Config := ⟨10, 4, by decide, by decide⟩

-- The same threshold is exactly 2.5 line-sized units but exceeds the two whole lines.
example : cache.lineCapacity = 2 := by decide

example : tall.1.admissible 1 (5 / 8) cache := by
  apply (tall.property.2.1 1 (5 / 8) cache).2
  norm_num [cache, Real.rpow_one]

example : ¬ tall.1.admissible 1 (2 / 3) cache := by
  rw [tall.property.2.2.1 (2 / 3) cache]
  norm_num [cache]

example : ¬ tall.1.admissible 0 1 cache := by
  rw [tall.property.1 0 1 cache]
  simp

example : ¬ tall.1.admissible 1 0 cache := by
  rw [tall.property.2.2.1 0 cache]
  simp

private def noAccess (_ : Bool) : List ℕ := []

-- One trace function is checked on every admissible configuration and every input.
example : tall.1.analyzes noAccess (fun _ _ misses => misses = 0) 1 1 := by
  rw [tall.property.2.2.2 Bool noAccess _ 1 1]
  refine ⟨zero_lt_one, zero_lt_one, fun C _ _ => ?_⟩
  simp [noAccess, Config.cacheMisses, Config.run, Config.lineRequests, furthestInFuture_nil, misses]

example : ¬ tall.1.analyzes noAccess (fun _ x _ => x = false) 1 (5 / 8) := by
  rw [tall.property.2.2.2 Bool noAccess _ 1 (5 / 8)]
  intro h
  have hadm : tall.1.admissible 1 (5 / 8) cache := by
    apply (tall.property.2.2.1 (5 / 8) cache).2
    norm_num [cache]
  have contra : (true : Bool) = false := h.2.2 cache hadm true
  cases contra

end Cslib.Algorithms.Lean.IdealCache.Tests
