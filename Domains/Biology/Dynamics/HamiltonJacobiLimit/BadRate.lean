/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Params

/-!
# The bad-event bounds tend to zero

Draft. With `θ = δ K^{-e}` and `y = (M + 2 + a₂⁺/4) log K`, the two terms bounding the probability
of the bad event tend to zero.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Asymp Params

namespace BadRate

variable {a₁ a₂ : ℝ} {δ : ℕ → ℝ}

/-- **The martingale term.** -/
theorem tendsto_term1 (h : a₂ < a₁) (h1 : 0 < a₁) (hδ : ∀ k, 0 < δ k)
    (hs : Tendsto (fun k => KK k ^ (-a₂ / 4) / δ k) atTop (𝓝 0)) (C₁ c₀ T : ℝ) :
    Tendsto (fun k => (1 / δ k) * (4 * ((C₁ / KK k ^ ta a₁ a₂) *
      (T * Real.log (KK k) + 1)) / (c₀ * (Real.log (KK k) *
        (δ k * KK k ^ (-te a₁ a₂)) / 2) ^ 2))) atTop (𝓝 0) := by
  set a := ta a₁ a₂
  set e := te a₁ a₂
  set g := a - 2 * e - 3 * a₂ / 4
  have hg : 0 < g := gap1 h h1
  have hc := tendsto_log_KK
  have hA : Tendsto (fun k => (T * Real.log (KK k) + 1) / Real.log (KK k) ^ 2) atTop (𝓝 0) := by
    have e1 : Tendsto (fun k => T / Real.log (KK k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hc
    have e2 : Tendsto (fun k => 1 / Real.log (KK k) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hc)
    have := e1.add e2
    rw [add_zero] at this
    refine this.congr' ((hc.eventually_gt_atTop 0).mono fun k hk => ?_)
    field_simp
  have hB : Tendsto (fun k => (KK k ^ (-a₂ / 4) / δ k) ^ 3 * KK k ^ (-g)) atTop (𝓝 0) := by
    have := (hs.pow 3).mul (tendsto_rpow_neg_KK hg)
    simpa using this
  have hprod := (hA.mul hB).const_mul (16 * C₁ / c₀)
  rw [mul_zero, mul_zero] at hprod
  refine hprod.congr' ((hc.eventually_gt_atTop 0).mono fun k hk => ?_)
  have hK := KK_pos k
  have hδk := hδ k
  -- Express all powers through `u = K^{a₂/4}`, `v = K^e`, `w = K^a`.
  have hu : KK k ^ (-a₂ / 4) = 1 / KK k ^ (a₂ / 4) := by
    rw [show -a₂ / 4 = -(a₂ / 4) by ring, Real.rpow_neg hK.le, one_div]
  have hv : KK k ^ (-e) = 1 / KK k ^ e := by rw [Real.rpow_neg hK.le, one_div]
  have hw : KK k ^ (-g) = KK k ^ e * KK k ^ e *
      (KK k ^ (a₂ / 4) * KK k ^ (a₂ / 4) * KK k ^ (a₂ / 4)) / KK k ^ a := by
    have : -g = e + e + (a₂ / 4 + a₂ / 4 + a₂ / 4) - a := by simp only [g]; ring
    rw [this]
    simp only [Real.rpow_sub hK, Real.rpow_add hK]
  have hu0 : 0 < KK k ^ (a₂ / 4) := Real.rpow_pos_of_pos hK _
  have hv0 : 0 < KK k ^ e := Real.rpow_pos_of_pos hK _
  have hw0 : 0 < KK k ^ a := Real.rpow_pos_of_pos hK _
  simp only
  rw [hu, hv, hw]
  rcases eq_or_ne c₀ 0 with hc0 | hc0
  · simp [hc0]
  field_simp
  ring

/-- **The clock term.** -/
theorem tendsto_term2 {M C c₀ T : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hT : 0 ≤ T)
    (hδ : ∀ k, 0 < δ k) (hs : Tendsto (fun k => KK k ^ (-a₂ / 4) / δ k) atTop (𝓝 0)) :
    Tendsto (fun k => Real.exp (-((M + 2 + a2p a₂ / 4) * Real.log (KK k))) *
      ((1 + (1 / δ k) * (KK k ^ M * C)) * (T * Real.log (KK k) + 1)) / c₀) atTop (𝓝 0) := by
  have hc := tendsto_log_KK
  -- The bound `(1 + C) / c₀ * K^{-2} (T log K + 1)`.
  have hbound : Tendsto (fun k => (1 + C) / c₀ * ((KK k ^ (-(1 : ℝ)) * KK k ^ (-(1 : ℝ))) *
      (T * Real.log (KK k) + 1))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun k => T * (Real.log (KK k) * KK k ^ (-(1 : ℝ))) * KK k ^ (-(1 : ℝ)))
        atTop (𝓝 0) := by
      have := ((tendsto_log_mul_rpow_neg_KK one_pos).const_mul T).mul
        (tendsto_rpow_neg_KK one_pos)
      simpa using this
    have e2 := (tendsto_rpow_neg_KK one_pos).mul (tendsto_rpow_neg_KK one_pos)
    rw [mul_zero] at e2
    have := (e1.add e2).const_mul ((1 + C) / c₀)
    rw [add_zero, mul_zero] at this
    refine this.congr' (Eventually.of_forall fun k => ?_)
    ring
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ hbound
  · have := hδ k
    have hK := KK_pos k
    have hl : 0 ≤ Real.log (KK k) := Real.log_nonneg (one_lt_KK k).le
    positivity
  · filter_upwards [inv_δ_le (a₂ := a₂) hδ hs] with k hk
    have hK := KK_pos k
    have hK1 := one_lt_KK k
    have hl : 0 ≤ Real.log (KK k) := Real.log_nonneg hK1.le
    have hexp : Real.exp (-((M + 2 + a2p a₂ / 4) * Real.log (KK k))) =
        KK k ^ (-(M + 2 + a2p a₂ / 4)) := by
      rw [Real.rpow_def_of_pos hK]; ring_nf
    rw [hexp]
    have hp1 : KK k ^ (-(M + 2 + a2p a₂ / 4)) ≤ KK k ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hK1.le (by linarith [a2p_nonneg (a₂ := a₂)])
    have hp2 : KK k ^ (-(M + 2 + a2p a₂ / 4)) * (1 / δ k * (KK k ^ M * C)) ≤
        KK k ^ (-(2 : ℝ)) * C := by
      have : KK k ^ (-(M + 2 + a2p a₂ / 4)) * (KK k ^ (a2p a₂ / 4) * KK k ^ M) =
          KK k ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_add hK, ← Real.rpow_add hK]; ring_nf
      calc KK k ^ (-(M + 2 + a2p a₂ / 4)) * (1 / δ k * (KK k ^ M * C))
          ≤ KK k ^ (-(M + 2 + a2p a₂ / 4)) * (KK k ^ (a2p a₂ / 4) * (KK k ^ M * C)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hK _).le
            exact mul_le_mul_of_nonneg_right hk (mul_nonneg (Real.rpow_pos_of_pos hK _).le hC)
        _ = KK k ^ (-(2 : ℝ)) * C := by rw [← this]; ring
    have hT1 : 0 ≤ T * Real.log (KK k) + 1 := by positivity
    have h2eq : KK k ^ (-(2 : ℝ)) = KK k ^ (-(1 : ℝ)) * KK k ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hK]; norm_num
    rw [h2eq] at hp1 hp2
    rw [div_le_iff₀ hc₀]
    set w := KK k ^ (-(1 : ℝ)) * KK k ^ (-(1 : ℝ))
    have : (1 + C) / c₀ * (w * (T * Real.log (KK k) + 1)) * c₀ =
        (w + w * C) * (T * Real.log (KK k) + 1) := by
      field_simp
    rw [this]
    have hsum : KK k ^ (-(M + 2 + a2p a₂ / 4)) * (1 + 1 / δ k * (KK k ^ M * C)) ≤
        w + w * C := by rw [mul_add, mul_one]; linarith
    calc KK k ^ (-(M + 2 + a2p a₂ / 4)) * ((1 + 1 / δ k * (KK k ^ M * C)) *
          (T * Real.log (KK k) + 1))
        = KK k ^ (-(M + 2 + a2p a₂ / 4)) * (1 + 1 / δ k * (KK k ^ M * C)) *
          (T * Real.log (KK k) + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hT1

end BadRate

end WantedExt.Biology.HamiltonJacobiLimitWanted
