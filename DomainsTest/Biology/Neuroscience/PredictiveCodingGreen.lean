/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.PredictiveCodingGreen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Infinite

noncomputable section

open Domains.Biology.Neuroscience.PredictiveCodingAmplification

-- A constant multiplier pins the Fourier normalization at the zero layer.
example (n : ℕ) : green 0 0 0 n 0 = 1 := by
  simp [green, amplification, Complex.real_smul, sub_neg_eq_add, ← two_mul]
  have hp : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

-- The feedforward shift lands at positive layer one, not negative layer one.
example : green 1 0 0 1 1 = 1 := by
  simp [green, amplification, Complex.real_smul, Complex.ofReal_neg, ← Complex.exp_add,
    sub_neg_eq_add, ← two_mul]
  have hp : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

-- The feedback shift has the opposite orientation.
example : green 0 0 1 1 (-1) = 1 := by
  simp [green, amplification, Complex.real_smul, Complex.ofReal_neg, ← Complex.exp_add,
    sub_neg_eq_add, ← two_mul]
  have hp : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

-- Convolution with a Dirac initial sequence returns the kernel at the requested layer.
example (a b l : ℝ) (n : ℕ) (j : ℤ) :
    response a b l (fun k => if k = 0 then 1 else 0) n j = (green a b l n j).re := by
  rw [response, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

-- A nonzero Dirac location pins j-k rather than j+k in the convolution index.
example (a b l : ℝ) (n : ℕ) (j : ℤ) :
    response a b l (fun k => if k = 1 then 1 else 0) n j = (green a b l n (j - 1)).re := by
  rw [response, tsum_eq_single 1]
  · simp
  · intro k hk
    simp [hk]

-- An all-pass multiplier does not have a strict modulus gap away from a proposed zero tangency.
open Classical in
example : ¬ (∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
    θ ∉ ({0} : Finset ℝ) → ‖amplification 0 0 0 θ‖ < 1) := by
  intro h
  have hp : Real.pi ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hne : Real.pi ∉ ({0} : Finset ℝ) := by simp [Real.pi_ne_zero]
  simpa [amplification] using h Real.pi hp hne

-- An all-pass multiplier cannot satisfy the finite dissipative tangency predicate.
example : ¬ HasFiniteDissipativeTangencies 0 0 0 := by
  classical
  rintro ⟨K, _, hgap, _⟩
  obtain ⟨θ, hθ, hne⟩ := (Set.Icc_infinite
    (by linarith [Real.pi_pos] : -Real.pi < Real.pi)).exists_notMem_finset K
  simpa [amplification] using hgap θ hθ hne

-- A local expansion witness uses the source's positive even order and error inside exp.
example (a b l θ₀ c : ℝ) (σ : ℂ) (μ : ℕ) (r : ℝ → ℂ) (hμ : 0 < μ) (hσ : 0 < σ.re)
    (hr : Asymptotics.IsBigO (nhds 0) r (fun θ : ℝ => (θ : ℂ) ^ (2 * μ + 1)))
    (he : ∀ᶠ θ in nhds 0,
      amplification a b l (θ₀ + θ) / amplification a b l θ₀ =
        Complex.exp (-(c : ℂ) * (θ : ℂ) * Complex.I -
          σ * (θ : ℂ) ^ (2 * μ) + r θ)) : HasDissipativeTangency a b l θ₀ := by
  exact ⟨c, σ, μ, hμ, hσ, r, hr, he⟩

-- Modal stability is a separate, already-proved fact; no wanted target is used as a proof.
example : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
    ‖amplification (1 / 4) (1 / 2) (1 / 4) θ‖ ≤ 1 := by
  apply (all_modes_le_one_iff (a := 1 / 4) (b := 1 / 2) (l := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
  norm_num

end
