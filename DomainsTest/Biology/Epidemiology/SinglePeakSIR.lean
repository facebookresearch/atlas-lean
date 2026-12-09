/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SinglePeakSIR
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for single-peak SIR dynamics

Corollaries for constant and affine state-dependent contact rates with initial state
`(3 / 4, 1 / 4, 0)` exercise subcritical decay and a supercritical global maximum.
The affine rate has susceptible-coordinate derivative one throughout the projected simplex,
including its boundary. A constant-rate corollary also checks the attained logarithmic peak formula.
-/

open Filter Set WantedExt.Biology.SinglePeakSIRWanted
open scoped Topology

namespace DomainsTest.Biology.SinglePeakSIR

private theorem contactDomain_uniqueDiff : UniqueDiffOn ℝ contactDomain := by
  have hconv : Convex ℝ contactDomain := by
    intro p hp q hq a b ha hb hab
    change 0 ≤ a * p.1 + b * q.1 ∧ 0 ≤ a * p.2 + b * q.2 ∧
      a * p.1 + b * q.1 + (a * p.2 + b * q.2) ≤ 1
    refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
      add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hp.2.2 ha,
      mul_le_mul_of_nonneg_left hq.2.2 hb]
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  apply uniqueDiffOn_convex hconv
  refine ⟨(1 / 4, 1 / 4), ?_⟩
  apply interior_mono (s := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
    (t := contactDomain)
    (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩)
  rw [hopen.interior_eq]
  norm_num

private theorem affine_contact_hypotheses :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => 1 + p.1) contactDomain ∧
      (∀ p ∈ contactDomain, 0 ≤ 1 + p.1) ∧
      (∀ p ∈ contactDomain,
        fderivWithin ℝ (fun p : ℝ × ℝ => 1 + p.1) contactDomain p (1, 0) = 1) := by
  have hd (p : ℝ × ℝ) : HasFDerivAt (fun p : ℝ × ℝ => 1 + p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst.const_add 1
  refine ⟨(contDiff_one_iff_hasFDerivAt.2 ⟨_, continuous_const, hd⟩).contDiffOn,
    fun p hp => add_nonneg zero_le_one hp.1, ?_⟩
  intro p hp
  rw [fderivWithin_eq_fderiv (contactDomain_uniqueDiff p hp) (hd p).differentiableAt,
    (hd p).fderiv]
  rfl

example (x y z : ℝ → ℝ)
    (hsol : IsFeedbackSolution (fun p => 1 + p.1) 2 x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hx0 : x 0 = 3 / 4) (hy0 : y 0 = 1 / 4) :
    0 < y 0 ∧ (∀ t, 0 ≤ t → x t * (1 + x t) < 2) ∧
      AntitoneOn y (Ici 0) ∧ Tendsto y atTop (𝓝 0) := by
  have hf := affine_contact_hypotheses
  have h := (single_peak_dynamics (fun p => 1 + p.1) 2 x y z (by norm_num)
    hf.1 hf.2.1 (by intro p hp; rw [hf.2.2 p hp]; norm_num)
    hsol hstate).1 (by simp only [effectiveR, hx0]; norm_num)
  refine ⟨by rw [hy0]; norm_num, ?_, h.2⟩
  intro t ht
  simpa only [effectiveR, div_lt_one (by norm_num : (0 : ℝ) < 2)] using h.1 t ht

example (x y z : ℝ → ℝ)
    (hsol : IsFeedbackSolution (fun p => 1 + p.1) 1 x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hx0 : x 0 = 3 / 4) (hy0 : y 0 = 1 / 4) :
    ∃ p : ℝ, 0 < p ∧ (∀ t, 0 ≤ t → y t ≤ y p) ∧ Tendsto y atTop (𝓝 0) := by
  have hf := affine_contact_hypotheses
  obtain ⟨p, hp, hm, ha, hl⟩ := (single_peak_dynamics (fun p => 1 + p.1) 1 x y z
    (by norm_num) hf.1 hf.2.1 (by intro p hp; rw [hf.2.2 p hp]; norm_num)
    hsol hstate).2.1 (by simp only [effectiveR, hx0]; norm_num) (by rw [hy0]; norm_num)
  refine ⟨p, hp, ?_, hl⟩
  intro t ht
  by_cases htp : t ≤ p
  · exact hm ⟨ht, htp⟩ ⟨hp.le, le_rfl⟩ htp
  · exact ha self_mem_Ici (le_of_not_ge htp) (le_of_not_ge htp)

example (x y z : ℝ → ℝ)
    (hsol : IsFeedbackSolution (fun _ => 1) (7 / 8) x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hx0 : x 0 = 3 / 4) (hy0 : y 0 = 1 / 4) :
    0 < y 0 ∧ (∀ t, 0 ≤ t → x t < 7 / 8) ∧ AntitoneOn y (Ici 0) ∧ Tendsto y atTop (𝓝 0) := by
  have h := (single_peak_dynamics (fun _ => 1) (7 / 8) x y z (by norm_num)
    contDiffOn_const (by intro p hp; norm_num) (by intro p hp; simp)
    hsol hstate).1 (by simp only [effectiveR, hx0]; norm_num)
  refine ⟨by rw [hy0]; norm_num, ?_, h.2⟩
  intro t ht
  have hi := h.1 t ht
  simpa only [effectiveR, mul_one, div_lt_one (by norm_num : (0 : ℝ) < 7 / 8)] using hi

example (x y z : ℝ → ℝ)
    (hsol : IsFeedbackSolution (fun _ => 4) 1 x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hx0 : x 0 = 3 / 4) (hy0 : y 0 = 1 / 4) :
    ∃ p : ℝ, 0 < p ∧ (∀ t, 0 ≤ t → y t ≤ y p) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨p, hp, hm, ha, hl⟩ := (single_peak_dynamics (fun _ => 4) 1 x y z (by norm_num)
    contDiffOn_const (by intro p hp; norm_num) (by intro p hp; simp)
    hsol hstate).2.1 (by simp only [effectiveR, hx0]; norm_num) (by rw [hy0]; norm_num)
  refine ⟨p, hp, ?_, hl⟩
  intro t ht
  by_cases htp : t ≤ p
  · exact hm ⟨ht, htp⟩ ⟨hp.le, le_rfl⟩ htp
  · exact ha self_mem_Ici (le_of_not_ge htp) (le_of_not_ge htp)

example (x y z : ℝ → ℝ)
    (hsol : IsFeedbackSolution (fun _ => 4) 1 x y z)
    (hstate : ∀ t, 0 ≤ t → 0 ≤ x t ∧ 0 ≤ y t ∧ 0 ≤ z t ∧ x t + y t + z t = 1)
    (hx0 : x 0 = 3 / 4) (hy0 : y 0 = 1 / 4) (hz0 : z 0 = 0) :
    ∃ p : ℝ, 0 < p ∧
      (∀ t, 0 ≤ t → y t ≤ 3 / 4 + (1 / 4) * Real.log (1 / 4) -
        (1 / 4) * Real.log (3 / 4)) ∧
      y p = 3 / 4 + (1 / 4) * Real.log (1 / 4) - (1 / 4) * Real.log (3 / 4) := by
  have h := (single_peak_dynamics (fun _ => 4) 1 x y z (by norm_num)
    contDiffOn_const (by intro p hp; norm_num) (by intro p hp; simp)
    hsol hstate).2.2 4 (1 / 4) rfl (by norm_num) (by convert hx0 using 1; norm_num)
    hy0 hz0 (by norm_num) (by norm_num)
  norm_num only at h
  exact h

end DomainsTest.Biology.SinglePeakSIR
