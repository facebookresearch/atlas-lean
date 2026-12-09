/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Physiology.EntrainmentMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Tactic.NormNum
public import Domains.Biology.EntrainmentMap

/-! # Entrainment map of a forced circadian oscillator -/

@[expose] public section

namespace WantedExt.Biology.EntrainmentMapWanted

open scoped Topology ContDiff
open Domains.Biology.Physiology.EntrainmentMap

/-- **Stable fixed point of a circle map.** Fixed-point stability is measured in a local real
lift, including at the phase seam. -/
def StableFixedPoint (piMap : AddCircle (24 : ℝ) → AddCircle (24 : ℝ))
    (x : AddCircle (24 : ℝ)) : Prop :=
  Function.IsFixedPt piMap x ∧ ∃ (a d : ℝ) (p : ℝ → ℝ),
    (a : AddCircle (24 : ℝ)) = x ∧
    (∀ᶠ y in 𝓝 a, (p y : AddCircle (24 : ℝ)) = piMap (y : AddCircle (24 : ℝ))) ∧
    HasDerivAt p d a ∧ |d| < 1

end WantedExt.Biology.EntrainmentMapWanted
