/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.IndependenceRadius

open Set Submodule IndependenceRadius

-- Jiří Lebl, Basic Analysis II, v6.3, §8.1, Exercise 8.1.3, p. 18, https://www.jirka.org/ra/.
-- `deletion_iff` applies Mathlib’s `linearIndependent_iff_notMem_span`; here the remaining
-- indices are precisely those different from k.
example {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (v : Fin n → V) :
    LinearIndependent ℝ v ↔ ∀ k, span ℝ (v '' {j | j ≠ k}) < span ℝ (range v) := by
  have h (k : Fin n) : univ \ {k} = {j | j ≠ k} := by ext; simp
  simpa only [h] using (deletion_iff (K := ℝ) v)

-- The third vector of this triple is the sum of the first two; deleting it loses nothing.
example : ¬ LinearIndependent ℝ (![(1, 0), (0, 1), (1, 1)] : Fin 3 → ℝ × ℝ) := by
  intro h; let v : Fin 3 → ℝ × ℝ := ![(1, 0), (0, 1), (1, 1)]
  have he := (deletion_iff v).mp h 2
  apply he.not_ge; apply span_le.mpr; rintro _ ⟨j, rfl⟩
  have h0 : v 0 ∈ span ℝ (v '' (univ \ {(2 : Fin 3)})) := subset_span ⟨0, by decide, rfl⟩
  have h1 : v 1 ∈ span ℝ (v '' (univ \ {(2 : Fin 3)})) := subset_span ⟨1, by decide, rfl⟩
  fin_cases j
  · exact h0
  · exact h1
  · have H := (span ℝ (v '' (univ \ {(2 : Fin 3)}))).add_mem h0 h1
    convert H using 1; norm_num [v, Prod.mk_add_mk]

-- The perturbed columns can be dependent exactly at the threshold, not just above it.
example : (∃ w : Fin 4 → Fin 4 → ℝ, ¬ LinearIndependent ℝ w ∧ ∀ i, ‖Pi.single i 1 - w i‖ ≤ 1/4) ∧
    ¬ (∃ w : Fin 4 → Fin 4 → ℝ, ¬ LinearIndependent ℝ w ∧ ∀ i, ‖Pi.single i 1 - w i‖ ≤ 1/5) := by
  rw [coordinate_threshold 4 (by norm_num), coordinate_threshold 4 (by norm_num)]; norm_num

-- A normalized relation is the certificate even at radius zero. For an empty family,
-- independence cannot be lost even with an arbitrarily large perturbation budget.
example {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) :
    ¬ LinearIndependent ℝ v ↔ ∃ c : ι → ℝ, (∑ i, |c i|) = 1 ∧ ∑ i, c i • v i = 0 := by
  have H := perturbation_iff v 0
  constructor
  · intro hv; obtain ⟨c, hc, h⟩ := H.mp ⟨v, hv, fun _ => by simp⟩
    exact ⟨c, hc, norm_le_zero_iff.mp h⟩
  · rintro ⟨c, hc, h⟩; obtain ⟨w, hw, he⟩ := H.mpr ⟨c, hc, by simp [h]⟩
    have hwv : v = w := funext fun i => sub_eq_zero.mp (norm_le_zero_iff.mp (he i))
    rwa [hwv]

example (r : ℝ) (hr : 0 ≤ r) : ¬ ∃ w : Fin 0 → Fin 0 → ℝ, ¬ LinearIndependent ℝ w ∧
    ∀ i, ‖Pi.single i 1 - w i‖ ≤ r := by rw [coordinate_threshold 0 hr]; norm_num

-- Every independent family is stable on an open ball of positive radius. The same ball,
-- made closed, already contains a dependent family. No finite dimension is assumed for E.
example {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} (hv : LinearIndependent ℝ v) :
    ∃ r > 0, (∃ w : ι → E, ¬ LinearIndependent ℝ w ∧ ∀ i, ‖v i - w i‖ ≤ r) ∧
      ∀ s : ℝ, 0 ≤ s → s < r → ∀ w : ι → E, (∀ i, ‖v i - w i‖ ≤ s) → LinearIndependent ℝ w := by
  obtain ⟨c, -, -, h, hp⟩ := least_radius v
  refine ⟨_, hp.mpr hv, h.1.2, ?_⟩; intro s hs hs' w hw; by_contra hn
  exact hs'.not_ge (h.2 (show 0 ≤ s ∧ ∃ w : ι → E, ¬ LinearIndependent ℝ w ∧
    ∀ i, ‖v i - w i‖ ≤ s from ⟨hs, w, hn, hw⟩))
