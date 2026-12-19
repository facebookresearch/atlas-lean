/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Matrix.JordanTransientPeak
import MathlibExt.LinearAlgebra.Matrix.MatrixPowersDecay
import Mathlib.Analysis.CStarAlgebra.Matrix

open Filter Set Matrix JordanTransientPeak
open MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted
open scoped Topology ENNReal

-- Lebl II, Exercise 8.2.18(a–c): all positive powers with the Euclidean operator norm.
section
open scoped Matrix.Norms.L2Operator

example {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralRadius ℂ A ≤ (‖A‖₊ : ℝ≥0∞) ∧
    (∀ k : ℕ, 0 < k → spectralRadius ℂ A ≤ (‖A^k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) ∧
    (Tendsto (fun k : ℕ => A^k) atTop (𝓝 0) → spectralRadius ℂ A < 1) := by
  have h (k : ℕ) := spectrum.spectralRadius_le_pow_nnNorm_pow_one_div ℂ A k
  refine ⟨by simpa using h 0, ?_,
    (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one A).mp⟩
  intro k hk; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa using h k

end

open scoped Matrix.Norms.Operator

-- At r = 3/4 the threshold is 9/4: the third power alone attains the peak, of height 135/64.
example : let J := jordanBlock 2 (3/4 : ℝ)
    ‖J^3‖ = 135/64 ∧ ∀ k : ℕ, (∀ n : ℕ, ‖J^n‖ ≤ ‖J^k‖) ↔ k = 3 := by
  dsimp only
  have hr : (0 : ℝ) < 3/4 := by norm_num
  have h₁ : (3/4 : ℝ) < 1 := by norm_num
  refine ⟨by rw [(norm_profile hr h₁).1]; norm_num, fun k => ?_⟩
  rw [peak_iff hr h₁]
  constructor
  · rintro ⟨h, h'⟩; norm_num at h h'
    have lo : (2 : ℝ) < k := by linarith
    have hi : (k : ℝ) < 4 := by linarith
    have lo' : 2 < k := by exact_mod_cast lo
    have hi' : k < 4 := by exact_mod_cast hi
    omega
  · rintro rfl; norm_num

-- An integral threshold gives a tie at exactly the two neighboring exponents, including both ends.
example {r : ℝ} (hr : 0 < r) (h₁ : r < 1) {m : ℕ} (hc : r ^ 2 / (1 - r) = m) (k : ℕ) :
    (∀ n : ℕ, ‖jordanBlock 2 r ^ n‖ ≤ ‖jordanBlock 2 r ^ k‖) ↔ k = m ∨ k = m+1 := by
  rw [peak_iff hr h₁, hc]
  constructor
  · rintro ⟨h, h'⟩; have hlow : m ≤ k := by exact_mod_cast h
    have hhigh : k ≤ m+1 := by exact_mod_cast h'
    omega
  · rintro (rfl | rfl) <;> push_cast <;> constructor <;> linarith

-- Order of quantifiers: an arbitrarily large power is possible although the same matrix decays.
example : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Tendsto (fun k : ℕ => jordanBlock 2 r ^ k) atTop (𝓝 0) ∧
    ∃ k : ℕ, 100 < ‖jordanBlock 2 r ^ k‖ := by
  obtain ⟨r, hr, h₁, -, hlim, k, -, hk⟩ := unbounded_transient 100
  exact ⟨r, hr, h₁, hlim, k, hk⟩
