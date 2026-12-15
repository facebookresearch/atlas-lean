/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ODE.PlanarFlowStability
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum

/-! # Tests for the planar stability notions

* A constant curve is not a periodic orbit.
* On the empty domain no point is stable, globally asymptotically stable, a global centre or a
  global repellor, and no periodic orbit is isolated.
* The linear field `(x, y) ↦ (-x, y)` has a hyperbolic saddle at the origin.
-/

namespace MathlibExtTest.Analysis.ODE.PlanarFlowStability

open MathlibExt.Analysis.ODE.PlanarFlowStability

example (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    ¬ IsPeriodicOrbit f D (fun _ => q) := by
  rintro ⟨-, -, -, t, ht⟩
  exact ht rfl

example (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : ¬ IsStable f ∅ e := fun h => h.1

example (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : ¬ IsGloballyAsymptoticallyStable f ∅ e :=
  fun h => h.1.1

example (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : ¬ IsGlobalCentre f ∅ e := fun h => h.1.1

example (f : (ℝ × ℝ) → ℝ × ℝ) (e : ℝ × ℝ) : ¬ IsGlobalRepellor f ∅ e := fun h => h.1.1

example (f : (ℝ × ℝ) → ℝ × ℝ) : HasNoIsolatedPeriodicOrbits f ∅ :=
  fun _ hγ => absurd (hγ.2.1 0) (Set.notMem_empty _)

example : IsSaddle (fun q : ℝ × ℝ => (-q.1, q.2)) 0 := by
  let J : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hJ : (fun q : ℝ × ℝ => (-q.1, q.2)) = J := by
    funext q
    simp [J]
  refine ⟨by simp, J, hJ ▸ J.hasFDerivAt, -1, 1, by norm_num, by norm_num, (1, 0), (0, 1),
    by simp, by simp, by simp [J], by simp [J]⟩

end MathlibExtTest.Analysis.ODE.PlanarFlowStability
