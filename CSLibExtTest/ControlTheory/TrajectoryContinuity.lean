/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.TrajectoryContinuity

open ControlTheory

variable {W : Type*} [TopologicalSpace W]

private def register : Cslib.FLTS (W × W) W := ⟨fun x u => (x.2, u)⟩

private theorem registerStep : Continuous (fun p : (W × W) × W => register.tr p.1 p.2) :=
  (continuous_snd.comp continuous_fst).prodMk continuous_snd

-- The first observed value after one update comes from the starting state, not the new input.
example (x : W × W) (input : Nat → W) : observations register Prod.fst x input 1 = x.2 := by
  rw [observations_apply, trajectory_succ, trajectory_zero]
  rfl

example : Continuous (fun p : (W × W) × (Nat → W) =>
    observations register Prod.fst p.1 p.2) :=
  continuous_observations register Prod.fst registerStep continuous_fst

-- Tracking an exact time-indexed register trace defines a closed set of starting pairs.
example [T1Space W] (target : Nat → W × W) :
    IsClosed {p : (W × W) × (Nat → W) | ∀ n, trajectory register p.1 p.2 n = target n} := by
  simpa only [Set.mem_singleton_iff] using
    isClosed_safeTrajectoryPairs register registerStep (fun n => {target n})
      (fun _ => isClosed_singleton)

example [CompactSpace W] (safe : Nat → Set (W × W)) (closed : ∀ n, IsClosed (safe n)) :
    IsCompact {p : (W × W) × (Nat → W) | ∀ n, trajectory register p.1 p.2 n ∈ safe n} :=
  isCompact_safeTrajectoryPairs register registerStep safe closed
