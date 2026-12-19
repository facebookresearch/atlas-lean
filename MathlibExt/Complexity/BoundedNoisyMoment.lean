/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Real StatMech.Probability Finset

/-- **A bounded score loses high moments under near-identity noise.**
On a fair finite cube take a real score of absolute value at most one. For noise loss
$0\le e\le1$ and real order $q\ge2+2e$, the $q$th absolute moment at correlation $1-e$
is no larger than the moment at $1/\sqrt{1+2e}$. Both moments are at most the input's
second moment raised to $1+e$. The comparison includes the constant and zero scores.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.23, p. 273, which asks for the two comparisons between noisy
q-th moments and the input second moment when q≥2+2ε. Both comparisons, including the endpoint
values of ε, are proved here. -/
theorem bounded_noisy_moment {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {e q : ℝ} (he : e ∈ Set.Icc (0 : ℝ) 1) (hq : 2 + 2 * e ≤ q) :
    let r := 1 / sqrt (1+2*e)
    bnt_qnormPow q (boolNoiseOp (1-e) f) ≤ bnt_qnormPow q (boolNoiseOp r f) ∧
      bnt_qnormPow q (boolNoiseOp r f) ≤ (bnt_qnormPow 2 f) ^ (1+e) := by
  intro r; let p := 1+(q-1)/(1+2*e)
  have ep := he.1; have e1 := he.2; have dn : 0<1+2*e := by linarith
  have q2 : 2≤q := by linarith
  have p2 : 2≤p := by
    have := (le_div_iff₀ dn).mpr (by linarith : 1*(1+2*e)≤q-1)
    dsimp only [p]; linarith only [this]
  have pq : p≤q := by
    have h : q-1≤(q-1)*(1+2*e) := by nlinarith [mul_nonneg ep (by linarith : 0≤q-1)]
    have := (div_le_iff₀ dn).mpr h; dsimp only [p]; linarith only [this]
  have rp : 0<r := one_div_pos.mpr (sqrt_pos.mpr dn)
  have rs : r^2=1/(1+2*e) := by dsimp only [r]; rw [div_pow,sq_sqrt dn.le,one_pow]
  have dist : 1-e≤r := by
    apply (sq_le_sq₀ (sub_nonneg.mpr e1) rp.le).mp; rw [rs,le_div_iff₀ dn]
    nlinarith only [mul_nonneg (sq_nonneg e) (show 0≤3-2*e by linarith)]
  have normpow (g : BoolCube n → ℝ) : bnt_qnorm q g ^ q=bnt_qnormPow q g := by
    rw [bnt_qnorm, ← rpow_mul (bnt_qnormPow_nonneg ..),
      one_div_mul_cancel (by linarith : q≠0),rpow_one]
  have a := hypercontractivity_theorem (boolNoiseOp r f) (p := q) (q := q)
    (ρ := (1-e)/r) (by linarith) le_rfl (div_nonneg (sub_nonneg.mpr e1) rp.le) (by
      rw [div_self (by linarith : q-1≠0),sqrt_one]; exact (div_le_one rp).mpr dist)
  rw [boolNoiseOp_boolNoiseOp,div_mul_cancel₀ _ rp.ne'] at a
  have b := hypercontractivity_theorem f (p := p) (q := q) (ρ := r) (by linarith) pq rp.le (by
    apply (sq_le_sq₀ rp.le (sqrt_nonneg _)).mp
    rw [rs,sq_sqrt (div_nonneg (by linarith) (by linarith))]
    dsimp only [p]; rw [add_sub_cancel_left]; field_simp [show q-1 ≠ 0 by linarith]; rfl)
  refine ⟨?_,?_⟩
  · rw [← normpow, ← normpow (boolNoiseOp r f)]
    exact rpow_le_rpow (bnt_qnorm_nonneg ..) a (by linarith)
  let A := bnt_qnormPow 2 f
  have Ap : 0≤A := bnt_qnormPow_nonneg ..
  have point x : |f x|^(2:ℝ) ≤ 1 := rpow_le_one (abs_nonneg _) (hf x) (by norm_num)
  have small : A≤1 := by
    dsimp only [A,bnt_qnormPow,bnt_uexp]; rw [div_le_one (by positivity)]
    simpa [card_boolCube] using sum_le_sum (s := univ) fun x _ => point x
  have order : bnt_qnormPow p f ≤ A := by
    dsimp only [A,bnt_qnormPow,bnt_uexp]; apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun x _ => rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (hf x) (by norm_num) p2
  have rate : 1+e≤(1/p)*q := by
    rw [one_div_mul_eq_div,le_div_iff₀ (by linarith : 0<p)]; dsimp only [p]; field_simp
    nlinarith only [mul_nonneg ep (sub_nonneg.mpr hq)]
  rw [← normpow]; apply (rpow_le_rpow (bnt_qnorm_nonneg ..) b (by linarith)).trans
  rw [bnt_qnorm, ← rpow_mul (bnt_qnormPow_nonneg ..)]
  apply (rpow_le_rpow (bnt_qnormPow_nonneg ..) order (by positivity : 0≤1/p*q)).trans
  exact rpow_le_rpow_of_exponent_ge' Ap small (by linarith) rate

end BooleanCube
