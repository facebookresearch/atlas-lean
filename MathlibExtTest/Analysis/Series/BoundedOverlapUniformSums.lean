/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.BoundedOverlapUniformSums

open Filter Set MathlibExt.FunctionSeries
open scoped Topology

-- A single spike per point: exact equivalence with the amplitudes tending to zero off finite sets.
example {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    let f := fun i x : ι ↦ if i = x then a i else 0
    HasSumUniformly f (fun x ↦ ∑' i, f i x) ↔ Tendsto a cofinite (𝓝 0) := by
  let f := fun i x : ι ↦ if i = x then a i else 0
  change HasSumUniformly f (fun x ↦ ∑' i, f i x) ↔ Tendsto a cofinite (𝓝 0)
  have H (x : ι) : ∃ T : Finset ι, T.card ≤ 1 ∧ ∀ i ∉ T, f i x = 0 := by
    refine ⟨{x}, by simp, fun i hi ↦ ?_⟩
    have hix : i ≠ x := by simpa using hi
    simp [f, hix]
  rw [hasSumUniformly_iff_terms_of_bounded_overlap H, Metric.tendstoUniformly_iff,
    Metric.tendsto_nhds]
  constructor
  · intro h ε hε; filter_upwards [h ε hε] with i hi
    simpa [f, dist_comm] using hi i
  · intro h ε hε; filter_upwards [h ε hε] with i hi
    intro x; by_cases hix : i = x
    · simpa [f, hix, dist_comm] using hi
    · simpa [f, hix] using hε

-- A row may have two nonzero entries, not necessarily of the same sign.
example {f : ℕ → ℕ → ℝ} (hs : ∀ i x, i ≠ x → i ≠ x + 1 → f i x = 0)
    (hu : TendstoUniformly f (fun _ ↦ 0) atTop) : HasSumUniformly f (fun x ↦ ∑' i, f i x) := by
  apply (hasSumUniformly_iff_terms_of_bounded_overlap (d := 2) _).mpr
  · rwa [Nat.cofinite_eq_atTop]
  · intro x; refine ⟨{x, x + 1}, by simp, ?_⟩
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hs i x hi.1 hi.2

-- No uniform bound on overlap exists for the counterexample family.
example : ∃ f : ℕ → ℕ → ℝ, TendstoUniformly f (fun _ ↦ 0) atTop ∧
    (∀ x, HasSum (fun n ↦ f n x) 1) ∧
    ¬∃ d : ℕ, ∀ x, ∃ T : Finset ℕ, T.card ≤ d ∧ ∀ i ∉ T, f i x = 0 := by
  obtain ⟨f, _, hu, hp, hnot⟩ := exists_pointFinite_uniformly_null_not_uniformly_summable
  refine ⟨f, hu, fun x ↦ (hp x).2, ?_⟩
  rintro ⟨d, hd⟩
  exact hnot ((hasSumUniformly_iff_terms_of_bounded_overlap hd).mpr
    (Nat.cofinite_eq_atTop.symm ▸ hu)).summableUniformly
