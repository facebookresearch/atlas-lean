/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.ContinuousMap.IntervalCompactness.Cofinite
import Mathlib.Tactic

/-!
# Discrete cubes, indistinguishable points and a discontinuous pointwise limit
-/

open Set Filter Topology ContinuousMap.IntervalCompactness Function
open scoped unitInterval
noncomputable section
namespace IntervalCompactnessTest

example : CompactSpace C(ℕ, I) := (tychonoff ℕ).2.mpr inferInstance
example : CompactSpace {g : ℕ → I // Continuous g} := (tychonoff ℕ).1.mpr inferInstance
example : CompactSpace C(Empty, I) := (tychonoff Empty).2.mpr inferInstance
example : ¬ CompactSpace C(ℝ, I) := by
  intro h; have := (tychonoff ℝ).2.mp h
  have : Subsingleton ℝ := subsingleton_of_preconnected_totallyDisconnected
  exact zero_ne_one (Subsingleton.elim (0 : ℝ) 1)
example : ¬ CompactSpace {g : I → I // Continuous g} := interval_noncompact.1
example : ¬ CompactSpace C(I, I) := interval_noncompact.2

-- Interpolation is exact, including prescribed interval endpoints.
example (F : Finset ℝ) (v : ℝ → I) : ∃ g : C(ℝ, I), EqOn g v F :=
  (interpolate F v).mpr fun _ _ _ _ e => congrArg v (injective_stoneCechUnit_of_t35Space e)
example (F : Finset I) : ∃ g : C(I, I), EqOn g spike F :=
  (interpolate F spike).mpr fun _ _ _ _ e => congrArg spike (injective_stoneCechUnit_of_t35Space e)
example : spike ∈ closure {g : I → I | Continuous g} ∧ ¬ Continuous spike :=
  ⟨dense_of_t35 spike, spike_discontinuous⟩
example (k : ℕ → ℕ) (hk : StrictMono k) (f : C(I, I)) :
    ¬ Tendsto (fun n => powerMap (k n)) atTop (𝓝 f) := by
  intro h; have hc : Continuous ((⇑) : C(I, I) → I → I) := continuous_coeFun
  exact no_pointwise_subsequence k hk f ((hc.tendsto f).comp h)

example : ¬ DiscreteTopology (CofiniteTopology ℕ) := (cofinite_contrast ℕ).1
example : CompactSpace C(CofiniteTopology ℕ, I) := (cofinite_contrast ℕ).2.2
example : CompactSpace {g : CofiniteTopology ℕ → I // Continuous g} := (cofinite_contrast ℕ).2.1
example (f : C(CofiniteTopology ℕ, I)) : f (CofiniteTopology.of 4) = f (CofiniteTopology.of 9) :=
  (indistinguishable ..).mp (one_class ..) f
example (v : CofiniteTopology ℕ → I) (h : v (CofiniteTopology.of 4) ≠ v (CofiniteTopology.of 9)) :
    v ∉ closure {g : CofiniteTopology ℕ → I | Continuous g} :=
  fun hv => h ((closure_iff v).mp hv (one_class ..))

example {X : Type*} [TopologicalSpace X] (a b : X) :
    (∀ f : C(X, I), f a = f b) ↔ stoneCechUnit a = stoneCechUnit b := (indistinguishable ..).symm
example {X : Type*} [TopologicalSpace X] (h : CompactSpace C(X, I)) :
    IsHomeomorph (forgetTopology X) := same_topology X h

end IntervalCompactnessTest
