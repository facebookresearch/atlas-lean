/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Asymp

/-!
# The truncation exponent, the closeness scale and their limits

Draft. From the size/mesh exponents `a₂ < a₁` we choose the truncation exponent
`a = (a₂⁺ + a₁) / 2` and the closeness exponent `e = (a - 3 a₂⁺ / 4) / 4`, with closeness scale
`θ = δ K^{-e}`, and record the limits these choices satisfy.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Asymp

namespace Params

/-- The positive part of `a₂`. -/
noncomputable def a2p (a₂ : ℝ) : ℝ := max a₂ 0

/-- The truncation exponent. -/
noncomputable def ta (a₁ a₂ : ℝ) : ℝ := (a2p a₂ + a₁) / 2

/-- The closeness exponent. -/
noncomputable def te (a₁ a₂ : ℝ) : ℝ := (ta a₁ a₂ - 3 * a2p a₂ / 4) / 4

variable {a₁ a₂ : ℝ}

theorem a2p_nonneg : 0 ≤ a2p a₂ := le_max_right _ _
theorem le_a2p : a₂ ≤ a2p a₂ := le_max_left _ _

theorem ta_lt (h : a₂ < a₁) (h1 : 0 < a₁) : ta a₁ a₂ < a₁ := by
  unfold ta a2p; rcases le_total a₂ 0 with h0 | h0
  · rw [max_eq_right h0]; linarith
  · rw [max_eq_left h0]; linarith

theorem a2p_lt_ta (h : a₂ < a₁) (h1 : 0 < a₁) : a2p a₂ < ta a₁ a₂ := by
  unfold ta a2p; rcases le_total a₂ 0 with h0 | h0
  · rw [max_eq_right h0]; linarith
  · rw [max_eq_left h0]; linarith

theorem ta_pos (h : a₂ < a₁) (h1 : 0 < a₁) : 0 < ta a₁ a₂ :=
  lt_of_le_of_lt a2p_nonneg (a2p_lt_ta h h1)

theorem te_pos (h : a₂ < a₁) (h1 : 0 < a₁) : 0 < te a₁ a₂ := by
  have := a2p_lt_ta h h1; have := a2p_nonneg (a₂ := a₂); unfold te; linarith

theorem gap1 (h : a₂ < a₁) (h1 : 0 < a₁) : 0 < ta a₁ a₂ - 2 * te a₁ a₂ - 3 * a₂ / 4 := by
  have := a2p_lt_ta h h1; have := a2p_nonneg (a₂ := a₂); have := le_a2p (a₂ := a₂)
  unfold te; linarith

theorem gap2 (h : a₂ < a₁) (h1 : 0 < a₁) : 0 < ta a₁ a₂ - te a₁ a₂ - a₂ / 4 := by
  have := a2p_lt_ta h h1; have := a2p_nonneg (a₂ := a₂); have := le_a2p (a₂ := a₂)
  unfold te; linarith

theorem gap3 (h : a₂ < a₁) (h1 : 0 < a₁) : a₂ / 4 - ta a₁ a₂ < 0 := by
  have := a2p_lt_ta h h1; have := a2p_nonneg (a₂ := a₂); have := le_a2p (a₂ := a₂)
  linarith

section Seq

variable {δ : ℕ → ℝ}

theorem tendsto_δ (hδ : ∀ k, 0 < δ k)
    (hδc : Tendsto (fun k => δ k * Real.log (KK k)) atTop (𝓝 0)) : Tendsto δ atTop (𝓝 0) := by
  have hev : ∀ᶠ k in atTop, 1 ≤ Real.log (KK k) := tendsto_log_KK.eventually_ge_atTop 1
  refine squeeze_zero' (Eventually.of_forall fun k => (hδ k).le) (hev.mono fun k hk => ?_) hδc
  nlinarith [hδ k]

theorem inv_δ_eq (k : ℕ) : 1 / δ k = KK k ^ (-a₂ / 4) / δ k * KK k ^ (a₂ / 4) := by
  have hK := KK_pos k
  rw [div_mul_eq_mul_div, ← Real.rpow_add hK, show -a₂ / 4 + a₂ / 4 = 0 by ring,
    Real.rpow_zero]

/-- `c θ → 0`. -/
theorem tendsto_cθ {e : ℝ} (he : 0 < e)
    (hδc : Tendsto (fun k => δ k * Real.log (KK k)) atTop (𝓝 0)) :
    Tendsto (fun k => Real.log (KK k) * (δ k * KK k ^ (-e))) atTop (𝓝 0) := by
  have := hδc.mul (tendsto_rpow_neg_KK he)
  rw [zero_mul] at this
  refine this.congr' (Eventually.of_forall fun k => ?_)
  ring

/-- `1 / (δ K^a) → 0`. -/
theorem tendsto_inv_δ_rpow {a : ℝ} (ha : a₂ / 4 - a < 0) (hδ : ∀ k, 0 < δ k)
    (hs : Tendsto (fun k => KK k ^ (-a₂ / 4) / δ k) atTop (𝓝 0)) :
    Tendsto (fun k => 1 / (δ k * KK k ^ a)) atTop (𝓝 0) := by
  have h2 := tendsto_rpow_neg_KK (e := -(a₂ / 4 - a)) (by linarith)
  have := hs.mul h2
  rw [zero_mul] at this
  refine this.congr' (Eventually.of_forall fun k => ?_)
  have hK := KK_pos k
  have hδk := hδ k
  have h3 : KK k ^ (-a₂ / 4) * KK k ^ (a₂ / 4) = 1 := by
    rw [← Real.rpow_add hK, show -a₂ / 4 + a₂ / 4 = 0 by ring, Real.rpow_zero]
  simp only
  rw [neg_neg, Real.rpow_sub hK, div_mul_div_comm, h3]

/-- `K^{a - e} δ → ∞`. -/
theorem tendsto_rpow_mul_δ {a e : ℝ} (hg : 0 < a - e - a₂ / 4) (hδ : ∀ k, 0 < δ k)
    (hs : Tendsto (fun k => KK k ^ (-a₂ / 4) / δ k) atTop (𝓝 0)) :
    Tendsto (fun k => KK k ^ (a - e) * δ k) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_KK hg)
  have hev := (tendsto_order.1 hs).2 1 one_pos
  filter_upwards [hev] with k hk
  have hK := KK_pos k
  have hδk := hδ k
  have hs0 : 0 < KK k ^ (-a₂ / 4) := Real.rpow_pos_of_pos hK _
  rw [div_lt_one hδk] at hk
  have : KK k ^ (a - e - a₂ / 4) = KK k ^ (a - e) * KK k ^ (-a₂ / 4) := by
    rw [← Real.rpow_add hK]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_left hk.le (Real.rpow_pos_of_pos hK _).le

/-- Eventually `1 / δ ≤ K^{a₂⁺ / 4}`. -/
theorem inv_δ_le (hδ : ∀ k, 0 < δ k)
    (hs : Tendsto (fun k => KK k ^ (-a₂ / 4) / δ k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, 1 / δ k ≤ KK k ^ (a2p a₂ / 4) := by
  have hev := (tendsto_order.1 hs).2 1 one_pos
  filter_upwards [hev] with k hk
  have hK := KK_pos k
  rw [inv_δ_eq (a₂ := a₂)]
  have h1 : KK k ^ (a₂ / 4) ≤ KK k ^ (a2p a₂ / 4) :=
    Real.rpow_le_rpow_of_exponent_le (one_lt_KK k).le (by linarith [le_a2p (a₂ := a₂)])
  have h0 : 0 ≤ KK k ^ (-a₂ / 4) / δ k := div_nonneg (Real.rpow_pos_of_pos hK _).le (hδ k).le
  calc KK k ^ (-a₂ / 4) / δ k * KK k ^ (a₂ / 4) ≤ 1 * KK k ^ (a₂ / 4) :=
        mul_le_mul_of_nonneg_right hk.le (Real.rpow_pos_of_pos hK _).le
    _ ≤ KK k ^ (a2p a₂ / 4) := by rw [one_mul]; exact h1

end Seq

end Params

end WantedExt.Biology.HamiltonJacobiLimitWanted
