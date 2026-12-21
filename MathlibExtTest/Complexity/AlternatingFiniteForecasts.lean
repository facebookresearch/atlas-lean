/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AlternatingFiniteForecasts
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Filter
open scoped Topology

example {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (pos : ∀ i, 0 < p i)
    (A : I → I) (j : I) (f : I → ℝ) :
    let avg := fun (L : I → I) (g : I → ℝ) i =>
      (∑ k with L k = L i, p k * g k) / (∑ k with L k = L i, p k)
    let T := fun g => avg (fun _ => j) (avg A g)
    ∀ i, Tendsto (fun n => T^[n] f i) atTop (𝓝 ((∑ k, p k * f k) / ∑ k, p k)) := by
  intro avg T
  have comp i k : j = j ↔ Relation.EqvGen (fun i k => A i = A k ∨ j = j) i k :=
    ⟨fun _ => Relation.EqvGen.rel _ _ (Or.inr rfl), fun _ => rfl⟩
  obtain ⟨_, _, h⟩ := alternating_finite_forecasts p pos A (fun _ => j) (fun _ => j) comp
  intro i; simpa [T, avg] using (h f).2 i
