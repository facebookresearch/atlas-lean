/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.RationalCauchyCompleteness
import Mathlib.NumberTheory.Real.Irrational

/-! # Testing rational Cauchy completeness on the rational and real fields -/

open Filter Set Topology

namespace RationalCauchyCompletenessTest

private lemma real_convergence (u : ℕ → ℚ) (hu : CauchySeq u) :
    ∃ a : ℝ, Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete (Rat.uniformContinuous_coe_real.comp_cauchySeq hu)

-- Completeness in the rationals themselves would force the rational embedding to hit √2.
example : ¬ (∀ u : ℕ → ℚ, CauchySeq u → ∃ a : ℚ, Tendsto u atTop (𝓝 a)) := by
  intro h
  let e : ℚ →+*o ℝ := ⟨Rat.castHom ℝ, Rat.cast_strictMono.monotone⟩
  obtain ⟨q, hq⟩ := Real.surjective_of_rat_cauchy_convergence e (by simpa using h) (√2)
  exact irrational_sqrt_two ⟨q, hq⟩

-- Both directions, with the actual ordered-field isomorphism and actual limiting sequences.
example : Nonempty (ℝ ≃+*o ℝ) :=
  (Real.rat_cauchy_convergence_iff_orderRingIso_real (K := ℝ) (fun _ _ ↦ exists_rat_btwn)).mp
    real_convergence

example (u : ℕ → ℚ) (hu : CauchySeq u) : ∃ a : ℝ, Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 a) :=
  (Real.rat_cauchy_convergence_iff_orderRingIso_real (K := ℝ) (fun _ _ ↦ exists_rat_btwn)).mpr
    ⟨OrderRingIso.refl ℝ⟩ u hu

-- Recover the supremum of a bounded set that does not contain it.
example : ∃ a : ℝ, IsLUB (Ioo 0 1) a ∧ a = 1 ∧ a ∉ Ioo (0 : ℝ) 1 := by
  have conv (u : ℕ → ℚ) (h : ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
      ∀ m ≥ N, ∀ n ≥ N, |u m - u n| < ε) :
      ∃ a : ℝ, Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 a) := by
    apply real_convergence
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨q, hq₀, hqε⟩ := exists_rat_btwn hε
    obtain ⟨N, hN⟩ := h q (by exact_mod_cast hq₀)
    refine ⟨N, fun m hm n hn ↦ lt_trans ?_ hqε⟩
    rw [Rat.dist_eq]
    exact_mod_cast hN m hm n hn
  obtain ⟨a, ha⟩ := Real.exists_isLUB_of_rat_cauchy_convergence (K := ℝ)
    (fun _ _ ↦ exists_rat_btwn) conv (s := Ioo 0 1) (nonempty_Ioo.mpr zero_lt_one)
    ⟨1, fun _ hx ↦ hx.2.le⟩
  have he := ha.unique (isLUB_Ioo zero_lt_one)
  exact ⟨a, ha, he, by simp [he]⟩

end RationalCauchyCompletenessTest
