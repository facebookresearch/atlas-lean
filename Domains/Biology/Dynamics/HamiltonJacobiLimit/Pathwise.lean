/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Good
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.CompTime
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Chain

/-!
# The pathwise argument: the path stays good

Draft. Helpers on the truncated compensator at jump times and in rescaled time, and the
induction over jumps showing that, when the observed log counts stay close to their
compensators, every state visited before the horizon is good.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology Fin.NatCast
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion ProbabilityTheory
open MathlibExt.Probability.Process

namespace Pathwise

variable {S : Type*}

theorem exists_hold_le {q : S → ℝ} {x : S} {ω : ℕ → (S → S) × ℝ} {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (hk : s < JumpHold.jumpTime q x ω (k + 1)) :
    ∃ j ≤ k, JumpHold.jumpTime q x ω j ≤ s ∧ s < JumpHold.jumpTime q x ω (j + 1) := by
  classical
  set j := Nat.findGreatest (fun n => JumpHold.jumpTime q x ω n ≤ s) k
  have h0 : JumpHold.jumpTime q x ω 0 ≤ s := by simpa [JumpHold.jumpTime] using hs
  have hjP : JumpHold.jumpTime q x ω j ≤ s :=
    Nat.findGreatest_spec (P := fun n => JumpHold.jumpTime q x ω n ≤ s) (Nat.zero_le k) h0
  refine ⟨j, Nat.findGreatest_le k, hjP, ?_⟩
  by_cases hjk : j < k
  · by_contra hc
    push Not at hc
    exact absurd (Nat.le_findGreatest (P := fun n => JumpHold.jumpTime q x ω n ≤ s)
      (Nat.succ_le_of_lt hjk) hc) (by omega)
  · have : j = k := le_antisymm (Nat.findGreatest_le k) (not_lt.mp hjk)
    rw [this]; exact hk

theorem compN_zero {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) (N : ℕ) :
    CompTime.compN q D x ω N 0 = 0 := by
  unfold CompTime.compN
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [min_eq_left (JumpHold.jumpTime_nonneg hq hE x _),
    min_eq_left (JumpHold.jumpTime_nonneg hq hE x _), sub_self, mul_zero]

/-- The truncated compensator at a jump time is the clock-weighted sum of drifts. -/
theorem compN_jumpTime {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {k N : ℕ} (hkN : k ≤ N) :
    CompTime.compN q D x ω N (JumpHold.jumpTime q x ω k) =
      ∑ j ∈ Finset.range k, (ω j).2 * D (ctmcJumpChain x ω j) := by
  have hmono := CadlagPath.jumpTime_mono hq hE (x := x)
  unfold CompTime.compN
  rw [← Finset.sum_range_add_sum_Ico _ hkN, Finset.sum_eq_zero (s := Finset.Ico k N)
    fun j hj => by
      have hj' := (Finset.mem_Ico.1 hj).1
      rw [min_eq_left (hmono (hj'.trans (Nat.le_succ j))), min_eq_left (hmono hj'), sub_self,
        mul_zero], add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
  rw [min_eq_right (hmono hj'), min_eq_right (hmono (Nat.le_succ j |>.trans hj')),
    CompTime.jumpTime_succ, add_sub_cancel_left]
  unfold JumpHold.holdingTime
  field_simp [(hq (ctmcJumpChain x ω j)).ne']

/-- Rescaled time: `t ↦ F (t c) / c` has right derivative `F'(t c)`. -/
theorem hasDerivWithinAt_rescale {F : ℝ → ℝ} {v c t : ℝ} (hc : 0 < c)
    (hF : HasDerivWithinAt F v (Ici (t * c)) (t * c)) :
    HasDerivWithinAt (fun u => F (u * c) / c) v (Ici t) t := by
  have hmap : MapsTo (fun u : ℝ => u * c) (Ici t) (Ici (t * c)) := fun u hu =>
    mul_le_mul_of_nonneg_right hu hc.le
  have h := hF.comp t ((hasDerivWithinAt_id t (Ici t)).mul_const c) hmap
  have h2 : HasDerivWithinAt (fun u => F (u * c) / c) (v * (1 * c) / c) (Ici t) t :=
    h.div_const c
  exact h2.congr_deriv (by field_simp)

theorem exponent_eq_log_div (K n : ℕ) : exponent K n = Real.log n / Real.log K := by
  unfold exponent; split_ifs with h
  · simp [h]
  · rfl

section Main

variable {m : ℕ+}

/-- **The path stays good.** If the observed log counts stay within `c θ` of their truncated
compensators while the path is good, every state visited before the horizon is good. -/
theorem stays_good {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar pmin Lp Lbd a a₁ M L' θ CR Bmax Ainit t : ℝ}
    (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (hpmin : 0 < pmin) (hpm : ∀ x, pmin ≤ p x) (hLp : 0 ≤ Lp)
    (hLbd : 0 ≤ Lbd) (hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y)
    (hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y)
    (ha : 0 < a) (h2 : (2 : ℝ) ≤ (K : ℝ) ^ a) (haθ : a ≤ a₁ - θ) (hθ0 : 0 ≤ θ)
    (hbdpos : ∀ x, (bbar + 2 * dbar) / (K : ℝ) ^ a ≤ b x - d x)
    (hR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (hM : Bmax + ((bbar + Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, Slopes.wt K m G ℓ) *
        (1 + 1 / (K : ℝ) ^ a) + 2 * dbar / (K : ℝ) ^ a) * (t / Real.log K) + θ ≤ M)
    (hL : Ainit + Lp / pmin * (Bmax - a₁) +
        (Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
          (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
            4 * Real.log K * θ / spacing m)) * CR +
          (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / (K : ℝ) ^ a)) *
          (t / Real.log K) + 2 * θ / spacing m ≤ L')
    (x : Population m) (hxg : Good.GoodState K m a M L' x) (hxa : ∀ i, a₁ ≤ exponent K (x i))
    (hxB : ∀ i, exponent K (x i) ≤ Bmax)
    (hxf : ∀ i, (exponent K (x (i + 1)) - exponent K (x i)) / spacing m ≤ Ainit)
    (hxb : ∀ i, (exponent K (x (i - 1)) - exponent K (x i)) / spacing m ≤ Ainit)
    (ω : Noise m) (hE : ∀ j, 0 ≤ (ω j).2) (D : Fin (m : ℕ) → Population m → ℝ) (N : ℕ)
    (hqD : ∀ i y, Good.GoodState K m a M L' y →
      EventJumpHold.holdRate (eventRate K m b d p G) y * D i y = LogCount.Lf K m b d p G y i)
    (hN : ∀ k, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k ≤ t →
      k < N)
    (hclose1 : ∀ i j s, (∀ j' ≤ j, Good.GoodState K m a M L' (ctmcJumpChain x ω j')) →
      JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω j ≤ s →
      s < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω (j + 1) →
      s ≤ t → |Real.log (ctmcJumpChain x ω j i) - Real.log (x i) -
        CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G)) (D i) x ω N s| ≤
          Real.log K * θ)
    (hclose2 : ∀ i k, (∀ j < k, Good.GoodState K m a M L' (ctmcJumpChain x ω j)) →
      JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k ≤ t →
      |Real.log (ctmcJumpChain x ω k i) - Real.log (x i) -
        CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G)) (D i) x ω N
          (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k)| ≤
          Real.log K * θ) :
    ∀ k, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k ≤ t →
      Good.GoodState K m a M L' (ctmcJumpChain x ω k) := by
  set q := EventJumpHold.holdRate (eventRate K m b d p G) with hqdef
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hmono := CadlagPath.jumpTime_mono hq0 hE (x := x)
  have hN0 : (0 : ℝ) < (K : ℝ) ^ a := by positivity
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have hbbar : 0 ≤ bbar := (hb 0).trans (hbb 0)
  have hdbar : 0 ≤ dbar := (hd 0).trans (hdb 0)
  have hpbar : 0 ≤ pbar := (hp 0).trans (hpb 0)
  have hW : 0 ≤ ∑ ℓ, Slopes.wt K m G ℓ :=
    Finset.sum_nonneg fun ℓ _ => Slopes.wt_nonneg hK.le hG0 ℓ
  have hCR : 0 ≤ CR := (Finset.sum_nonneg fun ℓ _ => mul_nonneg (Slopes.wt_nonneg hK.le hG0 ℓ)
    (Real.exp_pos _).le).trans hR
  have hlam : 0 ≤ Lp / pmin := div_nonneg hLp hpmin.le
  set C₁ := (bbar + Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, Slopes.wt K m G ℓ) *
    (1 + 1 / (K : ℝ) ^ a) + 2 * dbar / (K : ℝ) ^ a with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ := Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
    (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
      4 * Real.log K * θ / spacing m)) * CR +
    (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / (K : ℝ) ^ a) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hgoodN : ∀ y, Good.GoodState K m a M L' y → ∀ j, (K : ℝ) ^ a ≤ y j := fun y hy j =>
    Good.rpow_le_of_le_exponent hK (by have := hy.1 j; omega) (hy.2.1 j)
  -- One step of the induction.
  have step : ∀ k, (∀ j ≤ k, Good.GoodState K m a M L' (ctmcJumpChain x ω j)) →
      JumpHold.jumpTime q x ω (k + 1) ≤ t →
      Good.GoodState K m a M L' (ctmcJumpChain x ω (k + 1)) := by
    intro k hgood hTk
    set τ := JumpHold.jumpTime q x ω (k + 1) / Real.log K with hτ
    have hτ0 : 0 ≤ τ := div_nonneg (JumpHold.jumpTime_nonneg hq0 hE x _) hlogK.le
    have hτt : τ ≤ t / Real.log K := div_le_div_of_nonneg_right hTk hlogK.le
    set Â : Fin (m : ℕ) → ℝ → ℝ := fun i u =>
      exponent K (x i) + CompTime.compN q (D i) x ω N (u * Real.log K) / Real.log K with hÂ
    set Z : ℝ → Population m := fun u => JumpHold.path q x ω (u * Real.log K) with hZdef
    have hZ : ∀ u ∈ Ico 0 τ, ∃ j ≤ k, JumpHold.jumpTime q x ω j ≤ u * Real.log K ∧
        u * Real.log K < JumpHold.jumpTime q x ω (j + 1) ∧ Z u = ctmcJumpChain x ω j := by
      intro u hu
      have hs0 : 0 ≤ u * Real.log K := mul_nonneg hu.1 hlogK.le
      have hsk : u * Real.log K < JumpHold.jumpTime q x ω (k + 1) :=
        (lt_div_iff₀ hlogK).1 hu.2
      obtain ⟨j, hjk, h1, h2⟩ := exists_hold_le hs0 hsk
      exact ⟨j, hjk, h1, h2, JumpHold.path_eq_ctmcJumpChain hq0 hE h1 h2⟩
    have hZg : ∀ u ∈ Ico 0 τ, Good.GoodState K m a M L' (Z u) := fun u hu => by
      obtain ⟨j, hjk, -, -, hj⟩ := hZ u hu
      rw [hj]; exact hgood j hjk
    have hcont : ∀ i, ContinuousOn (Â i) (Icc 0 τ) := fun i =>
      (continuous_const.add (((CompTime.continuous_compN _ _ _ _ _).comp
        (continuous_id.mul continuous_const)).div_const _)).continuousOn
    have hder : ∀ i, ∀ u ∈ Ico 0 τ,
        HasDerivWithinAt (Â i) (LogCount.Lf K m b d p G (Z u) i) (Ici u) u := by
      intro i u hu
      obtain ⟨j, hjk, h1, h2, hj⟩ := hZ u hu
      have hjN : j < N := hN j ((hmono (hjk.trans (Nat.le_succ k))).trans hTk)
      have hd := CompTime.hasDerivWithinAt_compN hq0 (D i) x hE hjN h1 h2
      have hr := hasDerivWithinAt_rescale hlogK hd
      rw [hj, ← hqD i _ (hgood j hjk)]
      exact hr.const_add _
    have hθu : ∀ u ∈ Ico 0 τ, ∀ i, |exponent K (Z u i) - Â i u| ≤ θ := by
      intro u hu i
      obtain ⟨j, hjk, h1, h2, hj⟩ := hZ u hu
      have hut : u * Real.log K ≤ t :=
        h2.le.trans ((hmono (Nat.succ_le_succ hjk)).trans hTk)
      have hcl := hclose1 i j (u * Real.log K) (fun j' hj' => hgood j' (hj'.trans hjk)) h1 h2 hut
      rw [hj]
      simp only [hÂ]
      rw [exponent_eq_log_div, exponent_eq_log_div]
      have : Real.log (ctmcJumpChain x ω j i) / Real.log K - (Real.log (x i) / Real.log K +
          CompTime.compN q (D i) x ω N (u * Real.log K) / Real.log K) =
          (Real.log (ctmcJumpChain x ω j i) - Real.log (x i) -
            CompTime.compN q (D i) x ω N (u * Real.log K)) / Real.log K := by ring
      rw [this, abs_div, abs_of_pos hlogK, div_le_iff₀ hlogK]
      linarith
    have hZ2 : ∀ u ∈ Ico 0 τ, ∀ j, 2 ≤ Z u j := fun u hu j => (hZg u hu).1 j
    have hZN : ∀ u ∈ Ico 0 τ, ∀ j, (K : ℝ) ^ a ≤ Z u j := fun u hu j => hgoodN _ (hZg u hu) j
    have hZL : ∀ u ∈ Ico 0 τ, ∀ j ℓ, exponent K (Z u (j + ℓ)) - exponent K (Z u j) ≤
        L' * |Grid.rep (trait m ℓ)| := fun u hu => (hZg u hu).2.2.2
    have hÂ0 : ∀ i, Â i 0 = exponent K (x i) := fun i => by
      simp only [hÂ, zero_mul, compN_zero hq0 (D i) x hE N, zero_div, add_zero]
    -- (a) lower bound.
    have hlow : ∀ i, a₁ ≤ Â i τ := fun i => by
      have h := Deterministic.le_of_slope_nonneg (hcont i) (hder i) (fun u hu => by
        have h1 := Slopes.Lf_ge hK hb hd hp hG0 hbb hdb (Z u) (hZ2 u hu) i (G := G)
        have h3 : (bbar + 2 * dbar) / (Z u i : ℝ) ≤ (bbar + 2 * dbar) / (K : ℝ) ^ a :=
          div_le_div_of_nonneg_left (by positivity) hN0 (hZN u hu i)
        linarith [hbdpos (trait m i)]) τ ⟨hτ0, le_rfl⟩
      rw [hÂ0] at h
      linarith [hxa i]
    -- (b) upper bound.
    have hup : ∀ i, Â i τ ≤ Bmax + C₁ * (t / Real.log K) := fun i => by
      have h := Deterministic.fmax_le_of_isMax hK hb hd hp hG0 hbb hdb hpb hN0 Â Z hcont hder
        hZ2 hZN hθu τ ⟨hτ0, le_rfl⟩
      have h0 : MaxSlope.fmax Â 0 ≤ Bmax := by
        obtain ⟨j, hj⟩ := MaxSlope.exists_eq_fmax Â 0
        rw [← hj, hÂ0]; exact hxB j
      have := MaxSlope.le_fmax Â i τ
      have : C₁ * (τ - 0) ≤ C₁ * (t / Real.log K) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₁0
      linarith
    -- (c) gradient bounds.
    have hgrad : ∀ (s : Fin (m : ℕ)), |Grid.rep (trait m s)| ≤ spacing m →
        (∀ i, (exponent K (x (i + s)) - exponent K (x i)) / spacing m ≤ Ainit) →
        ∀ i, (Â (i + s) τ - Â i τ) / spacing m ≤
          Ainit + Lp / pmin * (Bmax - a₁) + C₂ * (t / Real.log K) := by
      intro s hs hxs i
      have h := Deterministic.fmax_gfun_le hK hb hd hp hG0 hbb hdb hpb hpmin hpm hLp hLbd hpLip
        hbdLip hN0 hR s hs Â Z hcont hder hZ2 hZN hZL hθu τ ⟨hτ0, le_rfl⟩
      have h2' := Deterministic.grad_le_of_gfun hlam s Â h (fun j => by rw [hÂ0, hÂ0]; exact hxs j)
        (fun j => by rw [hÂ0]; exact hxB j) hlow i
      have : C₂ * τ ≤ C₂ * (t / Real.log K) := mul_le_mul_of_nonneg_left hτt hC₂0
      linarith
    have hf := hgrad 1 Chain.abs_rep_trait_one_le hxf
    have hb' := hgrad (-1) Chain.abs_rep_trait_neg_one_le (fun i => by
      rw [← sub_eq_add_neg]; exact hxb i)
    -- Closeness at the jump.
    have hθτ : ∀ i, |exponent K (ctmcJumpChain x ω (k + 1) i) - Â i τ| ≤ θ := by
      intro i
      have hcl := hclose2 i (k + 1) (fun j hj => hgood j (Nat.lt_succ_iff.mp hj)) hTk
      simp only [hÂ, hτ, div_mul_cancel₀ _ hlogK.ne']
      rw [exponent_eq_log_div, exponent_eq_log_div]
      have : Real.log (ctmcJumpChain x ω (k + 1) i) / Real.log K - (Real.log (x i) / Real.log K +
          CompTime.compN q (D i) x ω N (JumpHold.jumpTime q x ω (k + 1)) / Real.log K) =
          (Real.log (ctmcJumpChain x ω (k + 1) i) - Real.log (x i) -
            CompTime.compN q (D i) x ω N (JumpHold.jumpTime q x ω (k + 1))) / Real.log K := by
        ring
      rw [this, abs_div, abs_of_pos hlogK, div_le_iff₀ hlogK]
      linarith
    exact Good.goodState_of_close hK ha h2 haθ hM hL (fun i => Â i τ) hlow hup hf
      (fun i => by have := hb' i; rwa [← sub_eq_add_neg] at this) _ hθτ
  -- The induction.
  have hall : ∀ k, JumpHold.jumpTime q x ω k ≤ t →
      ∀ j ≤ k, Good.GoodState K m a M L' (ctmcJumpChain x ω j) := by
    intro k
    induction k with
    | zero => intro _ j hj; rw [Nat.le_zero.mp hj]; exact hxg
    | succ k ih =>
      intro hT j hj
      have hgood := ih ((hmono (Nat.le_succ k)).trans hT)
      rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact hgood j (Nat.lt_succ_iff.mp h)
      · rw [le_antisymm hj h]; exact step k hgood hT
  exact fun k hk => hall k hk k le_rfl

/-- **Compensator bounds at all times**, once every state before the horizon is good. -/
theorem bounds_of_good {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x) (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y)
    {bbar dbar pbar pmin Lp Lbd a a₁ M L' θ CR Bmax Ainit t : ℝ}
    (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar)
    (hpb : ∀ x, p x ≤ pbar) (hpmin : 0 < pmin) (hpm : ∀ x, pmin ≤ p x) (hLp : 0 ≤ Lp)
    (hLbd : 0 ≤ Lbd) (hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y)
    (hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y)
    (hθ0 : 0 ≤ θ)
    (hbdpos : ∀ x, (bbar + 2 * dbar) / (K : ℝ) ^ a ≤ b x - d x)
    (hR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR)
    (x : Population m) (hxa : ∀ i, a₁ ≤ exponent K (x i))
    (hxB : ∀ i, exponent K (x i) ≤ Bmax)
    (hxf : ∀ i, (exponent K (x (i + 1)) - exponent K (x i)) / spacing m ≤ Ainit)
    (hxb : ∀ i, (exponent K (x (i - 1)) - exponent K (x i)) / spacing m ≤ Ainit)
    (ω : Noise m) (hE : ∀ j, 0 ≤ (ω j).2) (D : Fin (m : ℕ) → Population m → ℝ) (N : ℕ)
    (hqD : ∀ i y, Good.GoodState K m a M L' y →
      EventJumpHold.holdRate (eventRate K m b d p G) y * D i y = LogCount.Lf K m b d p G y i)
    (hN : ∀ k, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k ≤ t →
      k < N)
    (hclose1 : ∀ i j s, (∀ j' ≤ j, Good.GoodState K m a M L' (ctmcJumpChain x ω j')) →
      JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω j ≤ s →
      s < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω (j + 1) →
      s ≤ t → |Real.log (ctmcJumpChain x ω j i) - Real.log (x i) -
        CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G)) (D i) x ω N s| ≤
          Real.log K * θ)
    (hgoodall : ∀ k, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k ≤ t →
      Good.GoodState K m a M L' (ctmcJumpChain x ω k))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτt : τ ≤ t / Real.log K) :
    let Â : Fin (m : ℕ) → ℝ → ℝ := fun i u => exponent K (x i) +
      CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G)) (D i) x ω N
        (u * Real.log K) / Real.log K
    (∀ i, a₁ ≤ Â i τ) ∧
    (∀ i, Â i τ ≤ Bmax + ((bbar + Real.exp (2 * Real.log K * θ) * pbar *
        ∑ ℓ, Slopes.wt K m G ℓ) * (1 + 1 / (K : ℝ) ^ a) + 2 * dbar / (K : ℝ) ^ a) *
        (t / Real.log K)) ∧
    (∀ i, (Â (i + 1) τ - Â i τ) / spacing m ≤ Ainit + Lp / pmin * (Bmax - a₁) +
        (Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
          (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
            4 * Real.log K * θ / spacing m)) * CR +
          (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / (K : ℝ) ^ a)) *
          (t / Real.log K)) ∧
    (∀ i, (Â (i - 1) τ - Â i τ) / spacing m ≤ Ainit + Lp / pmin * (Bmax - a₁) +
        (Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
          (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
            4 * Real.log K * θ / spacing m)) * CR +
          (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / (K : ℝ) ^ a)) *
          (t / Real.log K)) := by
  intro Â
  have hÂ : ∀ i u, Â i u = exponent K (x i) + CompTime.compN
      (EventJumpHold.holdRate (eventRate K m b d p G)) (D i) x ω N (u * Real.log K) /
        Real.log K := fun i u => rfl
  set q := EventJumpHold.holdRate (eventRate K m b d p G) with hqdef
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hmono := CadlagPath.jumpTime_mono hq0 hE (x := x)
  have hN0 : (0 : ℝ) < (K : ℝ) ^ a := by positivity
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have hbbar : 0 ≤ bbar := (hb 0).trans (hbb 0)
  have hdbar : 0 ≤ dbar := (hd 0).trans (hdb 0)
  have hpbar : 0 ≤ pbar := (hp 0).trans (hpb 0)
  have hW : 0 ≤ ∑ ℓ, Slopes.wt K m G ℓ :=
    Finset.sum_nonneg fun ℓ _ => Slopes.wt_nonneg hK.le hG0 ℓ
  have hCR : 0 ≤ CR := (Finset.sum_nonneg fun ℓ _ => mul_nonneg (Slopes.wt_nonneg hK.le hG0 ℓ)
    (Real.exp_pos _).le).trans hR
  have hlam : 0 ≤ Lp / pmin := div_nonneg hLp hpmin.le
  set C₁ := (bbar + Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, Slopes.wt K m G ℓ) *
    (1 + 1 / (K : ℝ) ^ a) + 2 * dbar / (K : ℝ) ^ a with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C₂ := Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
    (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
      4 * Real.log K * θ / spacing m)) * CR +
    (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / (K : ℝ) ^ a) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hgoodN : ∀ y, Good.GoodState K m a M L' y → ∀ j, (K : ℝ) ^ a ≤ y j := fun y hy j =>
    Good.rpow_le_of_le_exponent hK (by have := hy.1 j; omega) (hy.2.1 j)
  set Z : ℝ → Population m := fun u => JumpHold.path q x ω (u * Real.log K) with hZdef
  have hZ : ∀ u ∈ Ico 0 τ, ∃ j, JumpHold.jumpTime q x ω j ≤ u * Real.log K ∧
      u * Real.log K < JumpHold.jumpTime q x ω (j + 1) ∧ Z u = ctmcJumpChain x ω j := by
    intro u hu
    have hs0 : 0 ≤ u * Real.log K := mul_nonneg hu.1 hlogK.le
    have hut : u * Real.log K < t := by
      have := (lt_div_iff₀ hlogK).1 (lt_of_lt_of_le hu.2 hτt); linarith
    have hTN : t < JumpHold.jumpTime q x ω N := by
      by_contra hc; push Not at hc; exact lt_irrefl _ (hN N hc)
    have hN1 : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0] at hTN; simp [JumpHold.jumpTime] at hTN; linarith
      · exact h0
    have hsk : u * Real.log K < JumpHold.jumpTime q x ω (N - 1 + 1) := by
      rw [Nat.sub_add_cancel hN1]; linarith
    obtain ⟨j, -, h1, h2⟩ := exists_hold_le hs0 hsk
    exact ⟨j, h1, h2, JumpHold.path_eq_ctmcJumpChain hq0 hE h1 h2⟩
  have hjt : ∀ u ∈ Ico 0 τ, ∀ j, JumpHold.jumpTime q x ω j ≤ u * Real.log K →
      JumpHold.jumpTime q x ω j ≤ t := fun u hu j h1 => by
    have := (lt_div_iff₀ hlogK).1 (lt_of_lt_of_le hu.2 hτt); linarith
  have hZg : ∀ u ∈ Ico 0 τ, Good.GoodState K m a M L' (Z u) := fun u hu => by
    obtain ⟨j, h1, -, hj⟩ := hZ u hu
    rw [hj]; exact hgoodall j (hjt u hu j h1)
  have hcont : ∀ i, ContinuousOn (Â i) (Icc 0 τ) := fun i =>
    (continuous_const.add (((CompTime.continuous_compN _ _ _ _ _).comp
      (continuous_id.mul continuous_const)).div_const _)).continuousOn
  have hder : ∀ i, ∀ u ∈ Ico 0 τ,
      HasDerivWithinAt (Â i) (LogCount.Lf K m b d p G (Z u) i) (Ici u) u := by
    intro i u hu
    obtain ⟨j, h1, h2, hj⟩ := hZ u hu
    have hjN : j < N := hN j (hjt u hu j h1)
    have hd := CompTime.hasDerivWithinAt_compN hq0 (D i) x hE hjN h1 h2
    have hr := hasDerivWithinAt_rescale hlogK hd
    rw [hj, ← hqD i _ (hgoodall j (hjt u hu j h1))]
    exact hr.const_add _
  have hθu : ∀ u ∈ Ico 0 τ, ∀ i, |exponent K (Z u i) - Â i u| ≤ θ := by
    intro u hu i
    obtain ⟨j, h1, h2, hj⟩ := hZ u hu
    have hut : u * Real.log K ≤ t := by
      have := (lt_div_iff₀ hlogK).1 (lt_of_lt_of_le hu.2 hτt); linarith
    have hcl := hclose1 i j (u * Real.log K) (fun j' hj' => hgoodall j'
      ((hmono hj').trans (hjt u hu j h1))) h1 h2 hut
    rw [hj]
    simp only [hÂ]
    rw [exponent_eq_log_div, exponent_eq_log_div]
    have : Real.log (ctmcJumpChain x ω j i) / Real.log K - (Real.log (x i) / Real.log K +
        CompTime.compN q (D i) x ω N (u * Real.log K) / Real.log K) =
        (Real.log (ctmcJumpChain x ω j i) - Real.log (x i) -
          CompTime.compN q (D i) x ω N (u * Real.log K)) / Real.log K := by ring
    rw [this, abs_div, abs_of_pos hlogK, div_le_iff₀ hlogK]
    linarith
  have hZ2 : ∀ u ∈ Ico 0 τ, ∀ j, 2 ≤ Z u j := fun u hu j => (hZg u hu).1 j
  have hZN : ∀ u ∈ Ico 0 τ, ∀ j, (K : ℝ) ^ a ≤ Z u j := fun u hu j => hgoodN _ (hZg u hu) j
  have hZL : ∀ u ∈ Ico 0 τ, ∀ j ℓ, exponent K (Z u (j + ℓ)) - exponent K (Z u j) ≤
      L' * |Grid.rep (trait m ℓ)| := fun u hu => (hZg u hu).2.2.2
  have hÂ0 : ∀ i, Â i 0 = exponent K (x i) := fun i => by
    simp only [hÂ, zero_mul, compN_zero hq0 (D i) x hE N, zero_div, add_zero]
  -- (a) lower bound.
  have hlow : ∀ i, a₁ ≤ Â i τ := fun i => by
    have h := Deterministic.le_of_slope_nonneg (hcont i) (hder i) (fun u hu => by
      have h1 := Slopes.Lf_ge hK hb hd hp hG0 hbb hdb (Z u) (hZ2 u hu) i (G := G)
      have h3 : (bbar + 2 * dbar) / (Z u i : ℝ) ≤ (bbar + 2 * dbar) / (K : ℝ) ^ a :=
        div_le_div_of_nonneg_left (by positivity) hN0 (hZN u hu i)
      linarith [hbdpos (trait m i)]) τ ⟨hτ0, le_rfl⟩
    rw [hÂ0] at h
    linarith [hxa i]
  -- (b) upper bound.
  have hup : ∀ i, Â i τ ≤ Bmax + C₁ * (t / Real.log K) := fun i => by
    have h := Deterministic.fmax_le_of_isMax hK hb hd hp hG0 hbb hdb hpb hN0 Â Z hcont hder
      hZ2 hZN hθu τ ⟨hτ0, le_rfl⟩
    have h0 : MaxSlope.fmax Â 0 ≤ Bmax := by
      obtain ⟨j, hj⟩ := MaxSlope.exists_eq_fmax Â 0
      rw [← hj, hÂ0]; exact hxB j
    have := MaxSlope.le_fmax Â i τ
    have : C₁ * (τ - 0) ≤ C₁ * (t / Real.log K) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₁0
    linarith
  -- (c) gradient bounds.
  have hgrad : ∀ (s : Fin (m : ℕ)), |Grid.rep (trait m s)| ≤ spacing m →
      (∀ i, (exponent K (x (i + s)) - exponent K (x i)) / spacing m ≤ Ainit) →
      ∀ i, (Â (i + s) τ - Â i τ) / spacing m ≤
        Ainit + Lp / pmin * (Bmax - a₁) + C₂ * (t / Real.log K) := by
    intro s hs hxs i
    have h := Deterministic.fmax_gfun_le hK hb hd hp hG0 hbb hdb hpb hpmin hpm hLp hLbd hpLip
      hbdLip hN0 hR s hs Â Z hcont hder hZ2 hZN hZL hθu τ ⟨hτ0, le_rfl⟩
    have h2' := Deterministic.grad_le_of_gfun hlam s Â h (fun j => by rw [hÂ0, hÂ0]; exact hxs j)
      (fun j => by rw [hÂ0]; exact hxB j) hlow i
    have : C₂ * τ ≤ C₂ * (t / Real.log K) := mul_le_mul_of_nonneg_left hτt hC₂0
    linarith
  refine ⟨hlow, hup, hgrad 1 Chain.abs_rep_trait_one_le hxf, fun i => ?_⟩
  have := hgrad (-1) Chain.abs_rep_trait_neg_one_le (fun i => by
    rw [← sub_eq_add_neg]; exact hxb i) i
  rwa [← sub_eq_add_neg] at this

end Main

end Pathwise

end WantedExt.Biology.HamiltonJacobiLimitWanted
