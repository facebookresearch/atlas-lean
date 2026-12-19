/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.StableContinuousApproximation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UnitInterval

open Set Function Filter MathlibExt.StableApproximation
open scoped Topology

-- For x/(n+1), the closed exhaustion covers precisely the origin, not the entire line.
example : ∃ C : ℕ → Set ℝ, Monotone C ∧ (∀ n, IsClosed (C n)) ∧ ⋃ n, C n = ({0} : Set ℝ) := by
  let s (n : ℕ) (x : ℝ) := 1 / ((n : ℝ) + 1) * x
  have hc (n : ℕ) : Continuous (s n) := continuous_const.mul continuous_id
  have hl (x : ℝ) : Tendsto (fun n ↦ s n x) atTop (𝓝 0) := by
    simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
  obtain ⟨C, hm, hC, he⟩ := closed_exhaustion_of_stability_locus (f := fun _ ↦ 0) s hc hl
  refine ⟨C, hm, fun n ↦ (hC n).1, he.trans ?_⟩
  ext x; constructor
  · intro hx
    obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, s n x = 0 from hx).exists
    exact (mul_eq_zero.mp hn).resolve_left (by positivity)
  · rintro rfl; exact .of_forall fun n ↦ by simp [s]

-- The countable closed cover by singleton rationals works for every real-valued function on ℚ.
example (f : ℚ → ℝ) : ∃ s : ℕ → ℚ → ℝ,
    (∀ n, Continuous (s n)) ∧ ∀ x, ∀ᶠ n in atTop, s n x = f x := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  apply (stable_approximation_iff_closed_cover f).mpr
  exact ⟨fun n ↦ {e n}, fun n ↦ ⟨isClosed_singleton, continuousOn_singleton f _⟩,
    (range_eq_iUnion e).symm.trans he.range_eq⟩

-- On ℝ the converse forces continuity on some nonempty open set, by the Baire theorem.
example (f : ℝ → ℝ) (h : ∃ s : ℕ → ℝ → ℝ,
    (∀ n, Continuous (s n)) ∧ ∀ x, ∀ᶠ n in atTop, s n x = f x) :
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧ ContinuousOn f U := by
  obtain ⟨C, hC, hU⟩ := (stable_approximation_iff_closed_cover f).mp h
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed (fun n ↦ (hC n).1) hU
  exact ⟨interior (C n), isOpen_interior, hn, (hC n).2.mono interior_subset⟩

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.16, p. 244 asks for pointwise
-- approximation of popcorn on [0,1]. The impossibility of eventual exactness everywhere is extra.
example (f : ℝ → ℝ) (hr : ∀ q : ℚ, 0 ≤ q → q ≤ 1 → f q = 1 / q.den)
    (hi : ∀ x ∈ Icc (0 : ℝ) 1, Irrational x → f x = 0) :
    IsBaireOne (fun x : Icc (0 : ℝ) 1 ↦ f x) ∧
      ¬∃ s : ℕ → Icc (0 : ℝ) 1 → ℝ, (∀ n, Continuous (s n)) ∧
        ∀ x, ∀ᶠ n in atTop, s n x = f x := by
  refine ⟨Real.isBaireOne_popcorn_Icc f hr hi, ?_⟩; rintro ⟨s, hc, he⟩
  have hm := popcorn_isMeagre_stability_locus f hr hi s hc fun x ↦
    tendsto_const_nhds.congr' ((he x).mono fun _ h ↦ h.symm)
  have hall : {x : Icc (0 : ℝ) 1 | ∀ᶠ n in atTop, s n x = f x} = univ := eq_univ_of_forall he
  rw [hall] at hm
  exact not_isMeagre_of_isGδ_of_dense isOpen_univ.isGδ dense_univ hm
