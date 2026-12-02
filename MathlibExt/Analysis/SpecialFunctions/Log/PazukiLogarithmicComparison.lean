/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Log.PazukiConstants

/-!
# Pazuki's Corollary 1.3 (1) from Theorem 1.1, the matrix lemma and Bost's bound

Let `g ≥ 1` and `r ≥ 2`. Pazuki deduces his Corollary 1.3 (1) from three bounds on real numbers:
for the theta height `h_Θ = h_Θ(A, L) ≥ 0`, the stable Faltings height `h_F = h_F^Del(A)` in
Deligne's normalization, and the period term `P = (1 / [K : ℚ]) ∑_σ log det(Im τ_σ)`,

* Theorem 1.1: `m(r, g) ≤ h_Θ - h_F / 2 - P / 4 ≤ M(r, g)`;
* the matrix lemma bound of Remark 1.2: `|P| ≤ C(g) log(H_Θ + 2)`, with `H_Θ = max(h_Θ, 1)`;
* Bost's lower bound, which Pazuki quotes in Remark 1.4: `h_F ≥ -(g / 2) log(2π)`.

From these, `|h_Θ - h_F / 2| ≤ C₁(g, r) log(H_Θ + 2)` (Corollary 1.3 (1)), and also
`|H_Θ - H_F / 2| ≤ C₁(g, r) log(H_Θ + 2)` with `H_F = max(h_F, 1)` (the form of Remark 1.5),
where `C₁(g, r) = 6 r^{2g} log(r^{2g})` (`Pazuki.abs_sub_le_C₁_mul_log_of_bounds`). The statement
is about real numbers: its hypotheses stand for the three inputs.

## Proof

By Theorem 1.1 and the matrix lemma, `|h_Θ - h_F / 2| ≤ max(|m|, M) + (C / 4) log(H_Θ + 2)`.
Replacing `h_Θ` by `H_Θ` changes the left-hand side by at most `1`, as `h_Θ ≥ 0`, and replacing
`h_F` by `H_F` changes it by at most `1/2 + (g / 4) log(2π)`, by Bost's bound. So both left-hand
sides are at most `K + (C / 4) log(H_Θ + 2)` with `K = max(|m|, M) + 3/2 + (g / 4) log(2π) ≥ 0`.
As `log(H_Θ + 2) ≥ log 3`, this is at most `(K / log 3 + C / 4) log(H_Θ + 2)`, and
`K / log 3 + C / 4 ≤ C₁(g, r)` is `Pazuki.firstComparison_constant_le`. Pazuki gives this
derivation for Corollary 1.3 (1) and no argument for Remark 1.5.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
read in arXiv:0907.1458v2: Theorem 1.1, Remark 1.2, Corollary 1.3 (1) and Remarks 1.4 and 1.5,
pp. 21–22, and the derivation from Theorem 1.1 in §5.2.1, p. 42.
-/

set_option autoImplicit false

open Real

namespace Pazuki

/-- **Pazuki's Corollary 1.3 (1), with the form of Remark 1.5, as an inequality of real
numbers.** Let `g ≥ 1`, `r ≥ 2`, and let `h_Θ ≥ 0`, `h_F`, `P` be real numbers with
`m(r, g) ≤ h_Θ - h_F / 2 - P / 4 ≤ M(r, g)` (Theorem 1.1, with `P` the average of
`log det(Im τ_σ)`), `|P| ≤ C(g) log(max(h_Θ, 1) + 2)` (the matrix lemma bound of Remark 1.2) and
`h_F ≥ -(g / 2) log(2π)` (Bost's lower bound). Then
`|h_Θ - h_F / 2| ≤ C₁(g, r) log(max(h_Θ, 1) + 2)` and
`|max(h_Θ, 1) - max(h_F, 1) / 2| ≤ C₁(g, r) log(max(h_Θ, 1) + 2)`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
read in arXiv:0907.1458v2: Corollary 1.3 (1) and Remark 1.5, pp. 21–22, and §5.2.1, p. 42. -/
public theorem abs_sub_le_C₁_mul_log_of_bounds (g r : ℕ) (hg : 1 ≤ g) (hr : 2 ≤ r)
    (hΘ hF P : ℝ) (h0 : 0 ≤ hΘ) (hbost : -((g : ℝ) / 2) * log (2 * π) ≤ hF)
    (hlow : m r g ≤ hΘ - hF / 2 - P / 4) (hup : hΘ - hF / 2 - P / 4 ≤ M r g)
    (hP : |P| ≤ C g * log (max hΘ 1 + 2)) :
    |hΘ - hF / 2| ≤ C₁ g r * log (max hΘ 1 + 2) ∧
      |max hΘ 1 - max hF 1 / 2| ≤ C₁ g r * log (max hΘ 1 + 2) := by
  set L := log (max hΘ 1 + 2) with hLdef
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  have hL3 : log 3 ≤ L :=
    log_le_log (by norm_num) (by linarith [le_max_right hΘ 1])
  have hL : 0 < L := hlog3.trans_le hL3
  have h2π : 0 ≤ (g : ℝ) / 4 * log (2 * π) :=
    mul_nonneg (by positivity) (log_nonneg (by linarith [two_le_pi]))
  set K := max |m r g| (M r g) + 3 / 2 + (g : ℝ) / 4 * log (2 * π) with hKdef
  have hmax0 : 0 ≤ max |m r g| (M r g) := (abs_nonneg _).trans (le_max_left _ _)
  have hK0 : 0 ≤ K := by linarith
  -- `K + (C / 4) L ≤ C₁ L`, from `Pazuki.firstComparison_constant_le`
  have hkey : K + C g / 4 * L ≤ C₁ g r * L := by
    have hKL : K ≤ K / log 3 * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
      exact mul_le_mul_of_nonneg_left hL3 hK0
    have := mul_le_mul_of_nonneg_right (firstComparison_constant_le g r hg hr) hL.le
    rw [add_mul] at this
    linarith
  -- Theorem 1.1 and the matrix lemma
  have hmid : |hΘ - hF / 2 - P / 4| ≤ max |m r g| (M r g) := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (m r g), le_max_left |m r g| (M r g)]
    · linarith [le_max_right |m r g| (M r g)]
  have hP4 : |P / 4| ≤ C g / 4 * L := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hfirst : |hΘ - hF / 2| ≤ max |m r g| (M r g) + C g / 4 * L := by
    have := abs_add_le (hΘ - hF / 2 - P / 4) (P / 4)
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨hf1, hf2⟩ := abs_le.1 hfirst
  -- replacing `h_Θ` by `H_Θ` and `h_F` by `H_F`
  have hΘ1 : hΘ ≤ max hΘ 1 := le_max_left _ _
  have hΘ2 : max hΘ 1 ≤ hΘ + 1 := max_le (by linarith) (by linarith)
  have hF1 : hF ≤ max hF 1 := le_max_left _ _
  have hF2 : max hF 1 ≤ hF + 1 + (g : ℝ) / 2 * log (2 * π) :=
    max_le (by linarith) (by linarith)
  refine ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

end Pazuki
