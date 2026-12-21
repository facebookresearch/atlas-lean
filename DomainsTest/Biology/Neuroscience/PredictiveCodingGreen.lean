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

-- Strictly dissipative tangency cannot describe a constant unit-modulus multiplier.
example : ¬ HasDissipativeTangency 0 0 0 0 := by
  rintro ⟨c, σ, μ, _, hσ, r, hr, he⟩
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp hr
  have hexp : Filter.Eventually (fun θ : ℝ =>
      (1 : ℂ) = Complex.exp (-(c : ℂ) * (θ : ℂ) * Complex.I -
        σ * (θ : ℂ) ^ (2 * μ) + r θ)) (nhds 0) := by
    simpa [amplification] using he
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hbound.and hexp)
  let t := min (ε / 2) (σ.re / (2 * C))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htC : C * t ≤ σ.re / 2 := by
    have h := min_le_right (ε / 2) (σ.re / (2 * C))
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp h
    dsimp [t]
    linarith
  have hsmall : C * t < σ.re := lt_of_le_of_lt htC (by linarith)
  obtain ⟨hbnd, heq⟩ := hball (y := t)
    (by simpa [Real.dist_eq, abs_of_pos ht] using htε)
  have hb : ‖r t‖ ≤ C * t ^ (2 * μ + 1) := by
    simpa [norm_pow, Complex.norm_real, abs_of_pos ht] using hbnd
  have hn := congrArg norm heq
  rw [norm_one, Complex.norm_exp] at hn
  have hz : (-(c : ℂ) * (t : ℂ) * Complex.I -
      σ * (t : ℂ) ^ (2 * μ) + r t).re = 0 := by
    simpa using hn.symm
  have hre : σ.re * t ^ (2 * μ) = (r t).re := by
    simp [Complex.mul_re, ← Complex.ofReal_pow] at hz
    linarith
  have hle : σ.re * t ^ (2 * μ) ≤ C * t ^ (2 * μ + 1) := by
    rw [hre]
    exact (Complex.re_le_norm (r t)).trans hb
  rw [pow_succ] at hle
  have hp : 0 < t ^ (2 * μ) := pow_pos ht _
  nlinarith [mul_pos (sub_pos.mpr hsmall) hp]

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
