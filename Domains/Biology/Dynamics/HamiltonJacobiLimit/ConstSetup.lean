/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.MD
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.BadRate
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Package

/-!
# The constants and the eventual fixed-`K` setup

Draft. With the bound `M`, the Lipschitz constant `L'`, the closeness scale `θ = δ K^{-e}` and the
clock threshold `y = (M + 2 + a₂⁺/4) log K`, the fixed-`K` hypotheses `Package.Setup` hold for all
large `k` (`K = k + 2`).
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Asymp Params

namespace ConstSetup

variable {b d p : Trait → ℝ} {G : ℝ → ℝ}

/-- The bound on the exponents. -/
noncomputable def Mc (D : MD.Data b d p G) (T Bnorm : ℝ) : ℝ :=
  (Bnorm + 1) + ((D.bbar + 2 * D.pbar * D.W) * 2 + 2 * D.dbar) * T + 1

/-- The Lipschitz constant. -/
noncomputable def Lc (D : MD.Data b d p G) (A T Bnorm a₁ : ℝ) : ℝ :=
  A + D.Lp / D.pmin * |Bnorm + 1 - a₁| +
    (D.Lbd + D.Lp / D.pmin * D.bbar + D.Lp / D.pmin * D.pbar * Real.exp 1 * D.W + 1) * T + 3

/-- The closeness scale. -/
noncomputable def θc (m : ℕ → ℕ+) (a₁ a₂ : ℝ) (k : ℕ) : ℝ :=
  spacing (m k) * KK k ^ (-te a₁ a₂)

/-- The clock threshold. -/
noncomputable def yc (D : MD.Data b d p G) (T Bnorm a₂ : ℝ) (k : ℕ) : ℝ :=
  (Mc D T Bnorm + 2 + a2p a₂ / 4) * Real.log (KK k)

theorem W_nonneg (D : MD.Data b d p G) : 0 ≤ D.W := by
  have := D.hW 1 one_pos le_rfl {0}
  simp only [Finset.sum_singleton, Int.cast_zero, zero_mul, Real.exp_zero, mul_one,
    one_mul] at this
  exact (D.hG0 0).trans this

theorem pbar_nonneg (D : MD.Data b d p G) : 0 ≤ D.pbar := (D.hp 0).trans (D.hpb 0)
theorem bbar_nonneg (D : MD.Data b d p G) : 0 ≤ D.bbar := (D.hb 0).trans (D.hbb 0)
theorem dbar_nonneg (D : MD.Data b d p G) : 0 ≤ D.dbar := (D.hd 0).trans (D.hdb 0)

theorem Mc_nonneg (D : MD.Data b d p G) {T Bnorm : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ Bnorm) :
    0 ≤ Mc D T Bnorm := by
  have := W_nonneg D; have := pbar_nonneg D; have := bbar_nonneg D; have := dbar_nonneg D
  unfold Mc; positivity

theorem Lc_nonneg (D : MD.Data b d p G) {A T Bnorm a₁ : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) :
    0 ≤ Lc D A T Bnorm a₁ := by
  have := W_nonneg D; have := pbar_nonneg D; have := bbar_nonneg D
  have := D.hLp; have := D.hLbd; have := D.hpmin
  unfold Lc; positivity

/-- **The fixed-`K` hypotheses hold eventually.** -/
theorem eventually_setup (D : MD.Data b d p G) {m : ℕ → ℕ+} {a₁ a₂ A T Bnorm CR : ℝ}
    (ha1 : 0 < a₁) (ha : a₂ < a₁)
    (hs : Tendsto (fun k => KK k ^ (-a₂ / 4) / spacing (m k)) atTop (𝓝 0))
    (hδc : Tendsto (fun k => spacing (m k) * Real.log (KK k)) atTop (𝓝 0))
    (hT : 0 ≤ T) (hB : 0 ≤ Bnorm)
    (hCR : ∀ h, 0 < h → h ≤ 1 → ∀ s : Finset ℤ, ∑ ℓ ∈ s,
      h * (G (h * ℓ) * Real.exp (Lc D A T Bnorm a₁ * |h * ℓ|)) ≤ CR) :
    ∀ᶠ k in atTop,
      Package.Setup (k + 2) (m k) b d p G D.bbar D.dbar D.pbar D.pmin D.Lp D.Lbd (ta a₁ a₂) a₁
        (Mc D T Bnorm) (Lc D A T Bnorm a₁) (θc m a₁ a₂ k) CR (Bnorm + 1) A
        (T * Real.log ((k + 2 : ℕ) : ℝ)) (yc D T Bnorm a₂ k) ∧
      spacing (m k) * Real.log ((k + 2 : ℕ) : ℝ) ≤ 1 ∧
      1 ≤ D.bmin * ((k + 2 : ℕ) : ℝ) ^ ta a₁ a₂ := by
  set a := ta a₁ a₂
  set e := te a₁ a₂
  have hapos : 0 < a := ta_pos ha ha1
  have hepos : 0 < e := te_pos ha ha1
  have hδpos : ∀ k, 0 < spacing (m k) := fun k => by unfold spacing; positivity
  have hδ0 := tendsto_δ hδpos hδc
  set L' := Lc D A T Bnorm a₁
  set M := Mc D T Bnorm
  set lam := D.Lp / D.pmin
  have hW := W_nonneg D
  have hpbar := pbar_nonneg D
  have hbbar := bbar_nonneg D
  have hdbar := dbar_nonneg D
  have hlam : 0 ≤ lam := div_nonneg D.hLp D.hpmin.le
  have hCR0 : 0 ≤ CR := by
    have := hCR 1 one_pos le_rfl ∅; simpa using this
  -- Limits.
  have hθ0 : Tendsto (θc m a₁ a₂) atTop (𝓝 0) := by
    have := hδ0.mul (tendsto_rpow_neg_KK hepos); rw [zero_mul] at this; exact this
  have hcθ : Tendsto (fun k => Real.log (KK k) * θc m a₁ a₂ k) atTop (𝓝 0) :=
    tendsto_cθ hepos hδc
  have hcε : Tendsto (fun k => Real.log (KK k) * KK k ^ (-e)) atTop (𝓝 0) :=
    tendsto_log_mul_rpow_neg_KK hepos
  have hiK : Tendsto (fun k => 1 / KK k ^ a) atTop (𝓝 0) := tendsto_inv_rpow_KK hapos
  have hiδK : Tendsto (fun k => 1 / (spacing (m k) * KK k ^ a)) atTop (𝓝 0) :=
    tendsto_inv_δ_rpow (gap3 ha ha1) hδpos hs
  have hε0 : Tendsto (fun k => KK k ^ (-e)) atTop (𝓝 0) := tendsto_rpow_neg_KK hepos
  -- The vanishing part of the Lipschitz margin.
  set V : ℕ → ℝ := fun k => (lam * D.Lp * spacing (m k) + D.pbar * (2 * Real.log (KK k) * lam *
      θc m a₁ a₂ k + 4 * Real.log (KK k) * θc m a₁ a₂ k / spacing (m k))) * CR +
    (2 / spacing (m k) + lam) * ((D.bbar + 2 * D.dbar + D.pbar * CR) / KK k ^ a)
  have hV : Tendsto V atTop (𝓝 0) := by
    have e1 : Tendsto (fun k => 4 * Real.log (KK k) * θc m a₁ a₂ k / spacing (m k)) atTop
        (𝓝 0) := by
      have := hcε.const_mul 4; rw [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun k => ?_)
      have := hδpos k; unfold θc; field_simp; rfl
    have e2 : Tendsto (fun k => (2 / spacing (m k) + lam) *
        ((D.bbar + 2 * D.dbar + D.pbar * CR) / KK k ^ a)) atTop (𝓝 0) := by
      have := ((hiδK.const_mul 2).add (hiK.const_mul lam)).mul_const
        (D.bbar + 2 * D.dbar + D.pbar * CR)
      rw [mul_zero, mul_zero, add_zero, zero_mul] at this
      refine this.congr' (Eventually.of_forall fun k => ?_)
      have := hδpos k; have := KK_pos k
      have : 0 < KK k ^ a := Real.rpow_pos_of_pos (KK_pos k) a
      field_simp
    have := ((((hδ0.const_mul (lam * D.Lp)).add (((hcθ.const_mul 2).const_mul lam).add
      e1 |>.const_mul D.pbar)).mul_const CR).add e2)
    simp only [mul_zero, add_zero, zero_mul] at this
    refine this.congr' (Eventually.of_forall fun k => ?_)
    simp only [V]; ring
  have hgrow := tendsto_rpow_mul_δ (gap2 ha ha1) hδpos hs
  -- Eventual facts.
  have E1 := (tendsto_order.1 hδc).2 1 one_pos
  have E2 := (tendsto_rpow_KK hapos).eventually_ge_atTop 2
  have E3 := (tendsto_order.1 hθ0).2 (min 1 (a₁ - a)) (lt_min one_pos (by
    linarith [ta_lt ha ha1]))
  have E4 := (tendsto_order.1 (hiK.const_mul (D.bbar + 2 * D.dbar))).2 D.gmin
    (by rw [mul_zero]; exact D.hgmin0)
  have E5 := (tendsto_order.1 hcθ).2 (Real.log 2 / 2) (by have := Real.log_pos one_lt_two; linarith)
  have E6 := (tendsto_order.1 hiK).2 1 one_pos
  have E7 := (tendsto_order.1 hV).2 1 one_pos
  have E8 := (tendsto_order.1 hε0).2 (1 / 2) (by norm_num)
  have E9 := hgrow.eventually_ge_atTop (4 * (M + 2 + a2p a₂ / 4))
  have E10 := (tendsto_rpow_KK hapos).eventually_ge_atTop (1 / D.bmin)
  filter_upwards [E1, E2, E3, E4, E5, E6, E7, E8, E9, E10] with k e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  have hK := KK_pos k
  have hK1 := one_lt_KK k
  have hc : 0 < Real.log (KK k) := Real.log_pos hK1
  have hδk := hδpos k
  have hKa : 0 < KK k ^ a := Real.rpow_pos_of_pos hK a
  have hθk : 0 < θc m a₁ a₂ k := mul_pos hδk (Real.rpow_pos_of_pos hK _)
  have hθ1 : θc m a₁ a₂ k ≤ 1 := e3.le.trans (min_le_left _ _)
  have hθa : θc m a₁ a₂ k ≤ a₁ - a := e3.le.trans (min_le_right _ _)
  have hh1 : spacing (m k) * Real.log (KK k) ≤ 1 := e1.le
  have hhpos : 0 < spacing (m k) * Real.log (KK k) := mul_pos hδk hc
  -- The Riemann bounds at step `h = δ c`.
  have hRin : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing (m k) * Real.log (KK k) *
      (G (spacing (m k) * Real.log (KK k) * ℓ) *
        Real.exp (L' * |spacing (m k) * Real.log (KK k) * ℓ|)) ≤ CR :=
    hCR _ hhpos hh1
  have hR := ModelConst.wt_sum_le (m := m k) (K := k + 2) (by omega) hRin
  have hW0 := ModelConst.wt_sum_le (m := m k) (K := k + 2) (by omega) (L := 0) (C := D.W)
    (D.hW _ hhpos hh1)
  simp only [zero_mul, mul_zero, Real.exp_zero, mul_one] at hW0
  set Wk := ∑ ℓ, Slopes.wt (k + 2) (m k) G ℓ
  have hWk0 : 0 ≤ Wk := Finset.sum_nonneg fun ℓ _ => Slopes.wt_nonneg (by omega) D.hG0 ℓ
  have hexp : Real.exp (2 * Real.log (KK k) * θc m a₁ a₂ k) ≤ 2 := by
    calc Real.exp (2 * Real.log (KK k) * θc m a₁ a₂ k) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log two_pos
  have hiKa : 1 / KK k ^ a ≤ 1 := e6.le
  have hTc : T * Real.log (KK k) / Real.log (KK k) = T := by field_simp
  refine ⟨⟨by omega, D.hb, D.hd, D.hp, D.hG0, D.hbb, D.hdb, D.hpb, D.hpmin, D.hpm, D.hLp, D.hLbd,
    D.hpLip, D.hbdLip, hapos, e2, by linarith, hθk, fun x => ?_, hR, ?_, ?_, ?_, ?_,
    mul_nonneg hT hc.le⟩, hh1, ?_⟩
  · -- `hbdpos`
    have := D.hgmin x
    have : (D.bbar + 2 * D.dbar) / KK k ^ a = (D.bbar + 2 * D.dbar) * (1 / KK k ^ a) := by ring
    linarith
  · -- `hM`
    change (Bnorm + 1) + ((D.bbar + Real.exp (2 * Real.log (KK k) * θc m a₁ a₂ k) * D.pbar * Wk) *
      (1 + 1 / KK k ^ a) + 2 * D.dbar / KK k ^ a) * (T * Real.log (KK k) / Real.log (KK k)) +
      θc m a₁ a₂ k ≤ M
    rw [hTc]
    have h1 : Real.exp (2 * Real.log (KK k) * θc m a₁ a₂ k) * D.pbar * Wk ≤ 2 * D.pbar * D.W := by
      have := mul_le_mul hexp (mul_le_mul_of_nonneg_left hW0 hpbar)
        (mul_nonneg hpbar hWk0) two_pos.le
      linarith [mul_assoc (Real.exp (2 * Real.log (KK k) * θc m a₁ a₂ k)) D.pbar Wk,
        mul_assoc 2 D.pbar D.W]
    have h2 : (D.bbar + Real.exp (2 * Real.log (KK k) * θc m a₁ a₂ k) * D.pbar * Wk) *
        (1 + 1 / KK k ^ a) ≤ (D.bbar + 2 * D.pbar * D.W) * 2 := by
      have hX : 0 ≤ D.bbar + Real.exp (2 * Real.log (KK k) * θc m a₁ a₂ k) * D.pbar * Wk := by
        positivity
      have : 0 ≤ 1 / KK k ^ a := by positivity
      nlinarith
    have h3 : 2 * D.dbar / KK k ^ a ≤ 2 * D.dbar := by
      rw [div_le_iff₀ hKa]; nlinarith [Real.one_le_rpow hK1.le hapos.le]
    have := mul_le_mul_of_nonneg_right (add_le_add h2 h3) hT
    simp only [M, Mc]
    linarith
  · -- `hL`
    change A + lam * (Bnorm + 1 - a₁) + (D.Lbd + lam * D.bbar + lam * D.pbar * Real.exp 1 * Wk +
      (lam * D.Lp * spacing (m k) + D.pbar * (2 * Real.log (KK k) * lam * θc m a₁ a₂ k +
        4 * Real.log (KK k) * θc m a₁ a₂ k / spacing (m k))) * CR +
      (2 / spacing (m k) + lam) * ((D.bbar + 2 * D.dbar + D.pbar * CR) / KK k ^ a)) *
      (T * Real.log (KK k) / Real.log (KK k)) + 2 * θc m a₁ a₂ k / spacing (m k) ≤ L'
    rw [hTc]
    have hVk : V k ≤ 1 := e7.le
    have h1 : lam * D.pbar * Real.exp 1 * Wk ≤ lam * D.pbar * Real.exp 1 * D.W :=
      mul_le_mul_of_nonneg_left hW0 (by positivity)
    have h2 : 2 * θc m a₁ a₂ k / spacing (m k) ≤ 1 := by
      unfold θc; rw [div_le_iff₀ hδk]; nlinarith
    have h3 : lam * (Bnorm + 1 - a₁) ≤ lam * |Bnorm + 1 - a₁| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hlam
    have hsum : D.Lbd + lam * D.bbar + lam * D.pbar * Real.exp 1 * Wk + V k ≤
        D.Lbd + lam * D.bbar + lam * D.pbar * Real.exp 1 * D.W + 1 := by linarith
    have := mul_le_mul_of_nonneg_right hsum hT
    simp only [V] at this
    simp only [L', Lc]
    linarith
  · -- `hy`
    have := Mc_nonneg D hT hB
    unfold yc; have := a2p_nonneg (a₂ := a₂); positivity
  · -- `hyκ`
    change (M + 2 + a2p a₂ / 4) * Real.log (KK k) * (2 / KK k ^ a) ≤
      Real.log (KK k) * (spacing (m k) * KK k ^ (-e)) / 2
    have hsplit : KK k ^ (a - e) = KK k ^ a * KK k ^ (-e) := by
      rw [← Real.rpow_add hK]; ring_nf
    rw [hsplit] at e9
    set X := M + 2 + a2p a₂ / 4
    have h1 : 4 * X / KK k ^ a ≤ spacing (m k) * KK k ^ (-e) := by
      rw [div_le_iff₀ hKa]
      calc 4 * X ≤ KK k ^ a * KK k ^ (-e) * spacing (m k) := e9
        _ = spacing (m k) * KK k ^ (-e) * KK k ^ a := by ring
    calc X * Real.log (KK k) * (2 / KK k ^ a) = Real.log (KK k) * (4 * X / KK k ^ a / 2) := by
          field_simp; ring
      _ ≤ Real.log (KK k) * (spacing (m k) * KK k ^ (-e) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = Real.log (KK k) * (spacing (m k) * KK k ^ (-e)) / 2 := by ring
  · -- `hKb`
    have h := (div_le_iff₀ D.hbmin0).1 e10
    rw [mul_comm] at h
    exact h

end ConstSetup

end WantedExt.Biology.HamiltonJacobiLimitWanted
