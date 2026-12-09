/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global convergence to the disease-free periodic solution

For positive `A`, `β₀`, `σ + g`, and `T`, with `criticalLevel < A` and `p₂(T) < p < p₁(T)`,
every solution nonnegative on `[0, ∞)` with `S(0) > 0` converges to the disease-free periodic
solution. An upper susceptible estimate gives infected decay; a logistic lower comparison
for the continuous ratio `S / diseaseFree` gives susceptible convergence.

## Main results

* `WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.tendsto_diseaseFree_of_p₂_lt`:
  global convergence to the disease-free periodic solution.

The private helpers
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.exists_decay_margin`,
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.diseaseFree_bounds`,
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.pulsed_bound`,
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.susceptible_eventually_le`,
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.infected_tendsto`,
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.ratio_regular`,
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.infected_continuous`,
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.susceptible_positive`, and
`WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted.susceptible_eventually_ge`
provide the comparison estimates and regularity used in the proof.

## References

* J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
  dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4 (Definition 3
  and Theorem A) and Sections 9–10.
-/

@[expose] public section

open Real Set Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt

private theorem exists_decay_margin {a b T : ℝ} (ha : a < 0) (hb : 0 < b) (hT : 0 < T) :
    ∃ ε : ℝ, 0 < ε ∧ Real.exp (a + b * ε * T) < 1 := by
  refine ⟨-a / (2 * b * T), div_pos (neg_pos.mpr ha) (by positivity), ?_⟩
  rw [Real.exp_lt_one_iff]
  have heq : b * (-a / (2 * b * T)) * T = -a / 2 := by
    field_simp
  rw [heq]
  linarith

private theorem diseaseFree_bounds (P : Params) {T p : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp0 : 0 ≤ p) (hp : p < P.p₁ T) (t : ℝ) :
    0 < P.fixedPoint T p ∧ P.fixedPoint T p ≤ P.diseaseFree T p t ∧
      P.diseaseFree T p t ≤ P.A := by
  have hq : 0 < exp (P.A * T) * (1 - p) - 1 := by
    have hp' : exp (-(P.A * T)) < 1 - p := by
      rw [Params.p₁] at hp
      linarith
    rw [exp_neg, ← one_div] at hp'
    have := (div_lt_iff₀ (exp_pos (P.A * T))).mp hp'
    nlinarith
  have hphase0 : 0 ≤ t - ⌊t / T⌋ * T := by
    have := Int.floor_le (t / T)
    have := (le_div_iff₀ hT).mp this
    linarith
  have hexp : exp (P.A * (T - (t - ⌊t / T⌋ * T))) ≤ exp (P.A * T) := by
    apply exp_le_exp.mpr
    nlinarith
  have hden : 0 < exp (P.A * T) * (1 - p) - 1 +
      p * exp (P.A * (T - (t - ⌊t / T⌋ * T))) := by positivity
  refine ⟨(P.fixedPoint_pos_iff hA hT).mpr hp, ?_, ?_⟩
  · rw [P.fixedPoint_eq hA hT, Params.diseaseFree]
    apply div_le_div_of_nonneg_left (by positivity) hden
    nlinarith [mul_le_mul_of_nonneg_left hexp hp0]
  · rw [Params.diseaseFree, div_le_iff₀ hden]
    nlinarith [mul_nonneg hp0 (exp_pos (P.A * (T - (t - ⌊t / T⌋ * T)))).le]

private theorem pulsed_bound {T k C : ℝ} (hT : 0 < T) (hk : 0 ≤ k) (N : ℕ)
    {f d : ℝ → ℝ} (h0 : f (N * T) ≤ C)
    (hr : ∀ n : ℕ, N ≤ n → ContinuousWithinAt f (Ici ((n : ℝ) * T)) (n * T))
    (hd : ∀ n : ℕ, N ≤ n → ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), HasDerivAt f (d t) t)
    (hn : ∀ t, N * T ≤ t → d t ≤ 0)
    (hp : ∀ n : ℕ, N ≤ n → ∃ L, Tendsto f (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
      f ((n + 1) * T) ≤ k * L) :
    ∀ n : ℕ, N ≤ n → ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T), f t ≤ k ^ (n - N) * C := by
  have ha : ∀ n : ℕ, N ≤ n → AntitoneOn f (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
    intro n hnN
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]
        exact (hr n hnN).mono Ico_subset_Ici_self
      · exact (hd n hnN t ⟨h, ht.2⟩).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun t ht => (hd n hnN t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hd n hnN t ht).deriv]
      exact hn t ((mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) hT.le).trans ht.1.le)
  have hstart : ∀ j : ℕ, f ((N + j : ℕ) * T) ≤ k ^ j * C := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      set n := N + j with hn
      have hnN : N ≤ n := by omega
      have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
      obtain ⟨L, hL, hstep⟩ := hp n hnN
      have hle : L ≤ f (n * T) := by
        apply le_of_tendsto hL
        filter_upwards [Ioo_mem_nhdsLT hab] with t ht
        exact ha n hnN ⟨le_rfl, hab⟩ (Ioo_subset_Ico_self ht) ht.1.le
      have hnext : f ((n + 1 : ℕ) * T) ≤ k ^ (j + 1) * C := by
        calc f ((n + 1 : ℕ) * T) ≤ k * L := by exact_mod_cast hstep
          _ ≤ k * f (n * T) := mul_le_mul_of_nonneg_left hle hk
          _ ≤ k * (k ^ j * C) := mul_le_mul_of_nonneg_left ih hk
          _ = k ^ (j + 1) * C := by ring
      simpa only [hn, Nat.add_assoc] using hnext
  intro n hnN t ht
  have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
  have hstartn := hstart (n - N)
  rw [Nat.add_sub_of_le hnN] at hstartn
  exact (ha n hnN ⟨le_rfl, hab⟩ ht ht.1).trans hstartn

private theorem susceptible_eventually_le (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 ≤ P.β₀) (hT : 0 < T) (hp0 : 0 ≤ p) (hp : p < P.p₁ T)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, S t - P.diseaseFree T p t < ε := by
  have hp1 : p < 1 := hp.trans P.p₁_lt_one
  set D := P.diseaseFree T p with hDdef
  have hD : P.IsSolution T p D 0 := P.isSolution_diseaseFree hA hT hp0 hp1
  have hb : ∀ t, 0 < P.fixedPoint T p ∧ P.fixedPoint T p ≤ D t ∧ D t ≤ P.A :=
    diseaseFree_bounds P hA hT hp0 hp
  have hpos : ∀ t, 0 < D t := fun t => (hb t).1.trans_le (hb t).2.1
  set f : ℝ → ℝ := fun t => (S t - D t) / (D t) ^ 2 * exp (P.A * t) with hf
  set d : ℝ → ℝ := fun t => -((S t - D t) ^ 2 + P.β₀ * I t * S t) /
    (D t) ^ 2 * exp (P.A * t) with hddef
  have hd : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T), HasDerivAt f (d t) t := by
    intro n t ht
    have hDt := hD.hasDerivAt_S n t ht
    have hmul := (((h.hasDerivAt_S n t ht).sub hDt).div (hDt.pow 2)
      (pow_ne_zero 2 (hpos t).ne')).mul (((hasDerivAt_id t).const_mul P.A).exp)
    convert hmul using 1
    · ext x
      rfl
    · dsimp [hddef]
      field_simp
      ring
  have hn : ∀ t, 0 ≤ t → d t ≤ 0 := by
    intro t ht
    have := hS t ht
    have := hI t ht
    have hnum : 0 ≤ (S t - D t) ^ 2 + P.β₀ * I t * S t := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (sq_nonneg _)) (exp_pos _).le
  have hr : ∀ n : ℕ, ContinuousWithinAt f (Ici ((n : ℝ) * T)) (n * T) := by
    intro n
    exact (((h.right_S n).sub (hD.right_S n)).div ((hD.right_S n).pow 2)
      (pow_ne_zero 2 (hpos _).ne')).mul (Continuous.continuousWithinAt (by fun_prop))
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpulse : ∀ n : ℕ, ∃ L, Tendsto f (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
      f ((n + 1) * T) ≤ (1 / (1 - p)) * L := by
    intro n
    obtain ⟨Ls, hLs, hSn⟩ := h.pulse_S n
    obtain ⟨Ld, hLd, hDn⟩ := hD.pulse_S n
    have hLdpos : 0 < Ld := (hb 0).1.trans_le
      (ge_of_tendsto hLd (Filter.Eventually.of_forall fun t => (hb t).2.1))
    refine ⟨(Ls - Ld) / Ld ^ 2 * exp (P.A * ((n + 1) * T)), ?_, ?_⟩
    · exact ((hLs.sub hLd).div (hLd.pow 2) (pow_ne_zero 2 hLdpos.ne')).mul
        (((show Continuous (fun t : ℝ => exp (P.A * t)) by fun_prop).tendsto _).mono_left
          nhdsWithin_le_nhds)
    · apply le_of_eq
      simp only [hf, hSn, hDn]
      field_simp
  set C := max (f 0) 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hbound := pulsed_bound (C := C) hT (one_div_nonneg.mpr hq.le) 0
    (by simpa only [Nat.cast_zero, zero_mul] using le_max_left (f 0) 0)
    (fun n _ => hr n) (fun n _ => hd n)
    (fun t ht => hn t (by simpa using ht)) (fun n _ => hpulse n)
  set r := exp (-(P.A * T)) / (1 - p) with hrdef
  have hr0 : 0 ≤ r := (div_pos (exp_pos _) hq).le
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one hq]
    rw [Params.p₁] at hp
    linarith
  have hestimate : ∀ t, 0 ≤ t → S t - D t ≤ P.A ^ 2 * C * r ^ ⌊t / T⌋₊ := by
    intro t ht
    set n := ⌊t / T⌋₊ with hn
    have hnt : (n : ℝ) * T ≤ t := by
      exact (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
    have htn : t < (n + 1) * T := by
      exact (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
    have hft := hbound n (Nat.zero_le n) t ⟨hnt, htn⟩
    have hpow0 : 0 ≤ (1 / (1 - p)) ^ n * C := by positivity
    have he : exp (-(P.A * t)) ≤ exp (-(P.A * (n * T))) := by
      apply exp_le_exp.mpr
      nlinarith
    have hsquare : (D t) ^ 2 ≤ P.A ^ 2 := by nlinarith [(hpos t).le, (hb t).2.2]
    have heq : S t - D t = f t * (D t) ^ 2 * exp (-(P.A * t)) := by
      have hexp : exp (P.A * t) * exp (-(P.A * t)) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      change S t - D t = (S t - D t) / D t ^ 2 * exp (P.A * t) * D t ^ 2 * exp (-(P.A * t))
      calc S t - D t = (S t - D t) * (exp (P.A * t) * exp (-(P.A * t))) := by
            rw [hexp, mul_one]
        _ = (S t - D t) / D t ^ 2 * exp (P.A * t) * D t ^ 2 * exp (-(P.A * t)) := by
            field_simp [(hpos t).ne']
    have hpow : (1 / (1 - p)) ^ n * exp (-(P.A * (n * T))) = r ^ n := by
      rw [show -(P.A * (n * T)) = (n : ℝ) * (-(P.A * T)) by ring,
        exp_nat_mul, ← mul_pow, hrdef]
      congr 1
      ring
    calc S t - D t = f t * (D t) ^ 2 * exp (-(P.A * t)) := heq
      _ ≤ ((1 / (1 - p)) ^ n * C) * (D t) ^ 2 * exp (-(P.A * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hft (sq_nonneg _)) (exp_pos _).le
      _ ≤ ((1 / (1 - p)) ^ n * C) * P.A ^ 2 * exp (-(P.A * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquare hpow0) (exp_pos _).le
      _ ≤ ((1 / (1 - p)) ^ n * C) * P.A ^ 2 * exp (-(P.A * (n * T))) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = P.A ^ 2 * C * r ^ n := by rw [← hpow]; ring
  have hlim : Tendsto (fun t => P.A ^ 2 * C * r ^ ⌊t / T⌋₊) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))).const_mul (P.A ^ 2 * C)
  filter_upwards [eventually_ge_atTop 0, hlim.eventually (gt_mem_nhds hε)] with t ht hlt
  exact (hestimate t ht).trans_lt hlt

private theorem infected_tendsto (P : Params) {T p ε : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hT : 0 < T) (hp0 : 0 ≤ p) (hp : p < P.p₁ T)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hupper : ∀ᶠ t in atTop, S t - P.diseaseFree T p t < ε)
    (hmargin : exp (P.β₀ * (P.A * T + log (1 - p)) - (P.σ + P.g) * T +
      P.β₀ * ε * T) < 1) : Tendsto I atTop (𝓝 0) := by
  have hp1 : p < 1 := hp.trans P.p₁_lt_one
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  set D := P.diseaseFree T p with hDdef
  have hD : P.IsSolution T p D 0 := P.isSolution_diseaseFree hA hT hp0 hp1
  have hb := diseaseFree_bounds P hA hT hp0 hp
  set δ := P.fixedPoint T p with hδ
  have hδpos : 0 < δ := (hb 0).1
  have hpos : ∀ t, 0 < D t := fun t => hδpos.trans_le (hb t).2.1
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hupper
  set N := ⌈max t₀ 0 / T⌉₊ with hN
  have hNT : max t₀ 0 ≤ N * T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
  have hNT0 : 0 ≤ (N : ℝ) * T := (le_max_right t₀ 0).trans hNT
  set c := P.β₀ * P.A - (P.σ + P.g) + P.β₀ * ε with hc
  set k := exp (P.β₀ * log (1 - p)) with hk
  set f : ℝ → ℝ := fun t => I t * exp (P.β₀ * log (D t) - c * t) with hf
  set d : ℝ → ℝ := fun t => P.β₀ * I t * exp (P.β₀ * log (D t) - c * t) *
    (S t - D t - ε) with hddef
  have hd : ∀ n : ℕ, N ≤ n → ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
      HasDerivAt f (d t) t := by
    intro n _ t ht
    have hlog : HasDerivAt (fun t => log (D t)) (P.A - D t) t := by
      convert (hD.hasDerivAt_S n t ht).log (hpos t).ne' using 1
      simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero]
      field_simp [(hpos t).ne']
    have hmul := (h.hasDerivAt_I n t ht).mul
      (((hlog.const_mul P.β₀).sub ((hasDerivAt_id t).const_mul c)).exp)
    convert hmul using 1
    · ext x
      rfl
    · dsimp [hddef, hc]
      ring
  have hn : ∀ t, (N : ℝ) * T ≤ t → d t ≤ 0 := by
    intro t ht
    have hIt := hI t (hNT0.trans ht)
    have hup := ht₀ t ((le_max_left t₀ 0).trans (hNT.trans ht))
    have hlast : S t - D t - ε ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlast
  have hr : ∀ n : ℕ, N ≤ n → ContinuousWithinAt f (Ici ((n : ℝ) * T)) (n * T) := by
    intro n _
    exact (h.right_I n).mul ((((hD.right_S n).log (hpos _).ne').const_mul P.β₀).sub
      (Continuous.continuousWithinAt (by fun_prop))).rexp
  have hpulse : ∀ n : ℕ, N ≤ n → ∃ L, Tendsto f (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
      f ((n + 1) * T) ≤ k * L := by
    intro n _
    obtain ⟨Ld, hLd, hDn⟩ := hD.pulse_S n
    have hLdpos : 0 < Ld := hδpos.trans_le
      (ge_of_tendsto hLd (Filter.Eventually.of_forall fun t => (hb t).2.1))
    refine ⟨I ((n + 1) * T) * exp (P.β₀ * log Ld - c * ((n + 1) * T)), ?_, ?_⟩
    · exact (h.pulse_I n).mul (((hLd.log hLdpos.ne').const_mul P.β₀).sub
        (((show Continuous (fun t : ℝ => c * t) by fun_prop).tendsto _).mono_left
          nhdsWithin_le_nhds)).rexp
    · apply le_of_eq
      change I ((n + 1) * T) * exp (P.β₀ * log (D ((n + 1) * T)) - c * ((n + 1) * T)) = _
      rw [hDn, log_mul hq.ne' hLdpos.ne']
      calc I ((n + 1) * T) * exp (P.β₀ * (log (1 - p) + log Ld) - c * ((n + 1) * T)) =
          I ((n + 1) * T) * (exp (P.β₀ * log (1 - p)) *
            exp (P.β₀ * log Ld - c * ((n + 1) * T))) := by
              congr 1
              rw [← exp_add]
              congr 1
              ring
        _ = k * (I ((n + 1) * T) * exp (P.β₀ * log Ld - c * ((n + 1) * T))) := by
          rw [hk]
          ring
  have hC0 : 0 ≤ f (N * T) := mul_nonneg (hI _ hNT0) (exp_pos _).le
  have hbound := pulsed_bound hT (exp_pos _).le N (le_refl (f (N * T))) hr hd hn hpulse
  set r := k * exp (c * T) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hrdef, hk, ← exp_add]
    convert hmargin using 1
    congr 1
    simp only [hc]
    ring
  set B := -P.β₀ * log δ + |c| * T with hB
  set K := f (N * T) * exp (B + c * (N * T)) with hK
  have hestimate : ∀ t, (N : ℝ) * T ≤ t → I t ≤ K * r ^ (⌊t / T⌋₊ - N) := by
    intro t ht
    have ht0 : 0 ≤ t := hNT0.trans ht
    set n := ⌊t / T⌋₊ with hn
    have hnt : (n : ℝ) * T ≤ t :=
      (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht0 hT.le))
    have htn : t < (n + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
    have hNn : N ≤ n := by
      have hlt : (N : ℝ) < n + 1 := lt_of_mul_lt_mul_right (ht.trans_lt htn) hT.le
      have : N < n + 1 := by exact_mod_cast hlt
      omega
    have hft := hbound n hNn t ⟨hnt, htn⟩
    have hlog := log_le_log hδpos (hb t).2.1
    have hphase : c * (t - n * T) ≤ |c| * T := by
      calc c * (t - n * T) ≤ |c| * (t - n * T) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (sub_nonneg.mpr hnt)
        _ ≤ |c| * T := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have he : exp (-P.β₀ * log (D t) + c * t) ≤ exp (B + c * (n * T)) := by
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hlog hβ.le
      simp only [hB]
      nlinarith
    have heq : I t = f t * exp (-P.β₀ * log (D t) + c * t) := by
      change I t = I t * exp (P.β₀ * log (D t) - c * t) * exp (-P.β₀ * log (D t) + c * t)
      rw [mul_assoc, ← exp_add, show P.β₀ * log (D t) - c * t +
        (-P.β₀ * log (D t) + c * t) = 0 by ring, exp_zero, mul_one]
    have hnreal : (n : ℝ) = N + (n - N : ℕ) := by
      exact_mod_cast (Nat.add_sub_of_le hNn).symm
    calc I t = f t * exp (-P.β₀ * log (D t) + c * t) := heq
      _ ≤ (k ^ (n - N) * f (N * T)) * exp (-P.β₀ * log (D t) + c * t) :=
          mul_le_mul_of_nonneg_right hft (exp_pos _).le
      _ ≤ (k ^ (n - N) * f (N * T)) * exp (B + c * (n * T)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = K * r ^ (n - N) := by
          rw [show B + c * (n * T) = (B + c * (N * T)) + (n - N : ℕ) * (c * T) by
            rw [hnreal]; ring, exp_add, exp_nat_mul, hK, hrdef, mul_pow]
          ring
  have hlim : Tendsto (fun t => K * r ^ (⌊t / T⌋₊ - N)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      ((tendsto_sub_atTop_nat N).comp
        (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT)))).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using hI t ht
  · filter_upwards [eventually_ge_atTop ((N : ℝ) * T)] with t ht using hestimate t ht

private theorem ratio_regular (P : Params) {T p : ℝ} (hA : 0 < P.A) (hT : 0 < T)
    (hp0 : 0 ≤ p) (hp : p < P.p₁ T) {S I : ℝ → ℝ} (h : P.IsSolution T p S I) :
    ContinuousOn (fun t => S t / P.diseaseFree T p t) (Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => S t / P.diseaseFree T p t)
        (P.diseaseFree T p t * (S t / P.diseaseFree T p t) * (1 - S t / P.diseaseFree T p t) -
          P.β₀ * I t * (S t / P.diseaseFree T p t)) (Ici t) t := by
  have hp1 : p < 1 := hp.trans P.p₁_lt_one
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  set D := P.diseaseFree T p with hDdef
  set w : ℝ → ℝ := fun t => S t / D t with hw
  have hD : P.IsSolution T p D 0 := P.isSolution_diseaseFree hA hT hp0 hp1
  have hb := diseaseFree_bounds P hA hT hp0 hp
  have hpos : ∀ t, 0 < D t := fun t => (hb t).1.trans_le (hb t).2.1
  have hd : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
      HasDerivAt w (D t * w t * (1 - w t) - P.β₀ * I t * w t) t := by
    intro n t ht
    convert (h.hasDerivAt_S n t ht).div (hD.hasDerivAt_S n t ht) (hpos t).ne' using 1
    simp only [hw, Pi.zero_apply]
    field_simp [(hpos t).ne']
    ring
  have hr : ∀ n : ℕ, ContinuousWithinAt w (Ici ((n : ℝ) * T)) (n * T) :=
    fun n => (h.right_S n).div (hD.right_S n) (hpos _).ne'
  have hleft : ∀ n : ℕ, Tendsto w (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 (w ((n + 1) * T))) := by
    intro n
    obtain ⟨Ls, hLs, hSn⟩ := h.pulse_S n
    obtain ⟨Ld, hLd, hDn⟩ := hD.pulse_S n
    have hLdpos : 0 < Ld := (hb 0).1.trans_le
      (ge_of_tendsto hLd (Filter.Eventually.of_forall fun t => (hb t).2.1))
    have heq : w ((n + 1) * T) = Ls / Ld := by
      change S ((n + 1) * T) / D ((n + 1) * T) = Ls / Ld
      rw [hSn, hDn]
      field_simp [hq.ne']
    rw [heq]
    exact hLs.div hLd hLdpos.ne'
  have hrightderiv : ∀ n : ℕ, HasDerivWithinAt w
      (D (n * T) * w (n * T) * (1 - w (n * T)) - P.β₀ * I (n * T) * w (n * T))
      (Ici (n * T)) (n * T) := by
    intro n
    have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo ((n : ℝ) * T) ((n + 1) * T))
    · exact fun t ht => (hd n t ht).differentiableAt.differentiableWithinAt
    · exact (hr n).mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self)
    · exact Ioo_mem_nhdsGT hab
    · have hco : ContinuousWithinAt (fun t => D t * w t * (1 - w t) - P.β₀ * I t * w t)
          (Ioi ((n : ℝ) * T)) (n * T) :=
        ((((hD.right_S n).mul (hr n)).mul (continuousWithinAt_const.sub (hr n))).sub
          ((continuousWithinAt_const.mul (h.right_I n)).mul (hr n))).mono Ioi_subset_Ici_self
      exact hco.tendsto.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hab)
        fun t ht => ((hd n t ht).deriv).symm)
  have hmem : ∀ t, 0 ≤ t → ∃ n : ℕ, (n : ℝ) * T ≤ t ∧ t < (n + 1) * T := by
    intro t ht
    exact ⟨⌊t / T⌋₊, (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le)),
      (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨n, hnt, htn⟩ := hmem t ht
    rcases eq_or_lt_of_le hnt with heq | hlt
    · rw [← heq]
      cases n with
      | zero => simpa using hr 0
      | succ n =>
        have hl := continuousWithinAt_Iio_iff_Iic.mp (hleft n)
        have hrn := hr (n + 1)
        push_cast at hrn ⊢
        have hc := hl.union hrn
        rw [Iic_union_Ici, continuousWithinAt_univ] at hc
        exact hc.continuousWithinAt
    · exact (hd n t ⟨hlt, htn⟩).continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨n, hnt, htn⟩ := hmem t ht
    rcases eq_or_lt_of_le hnt with heq | hlt
    · rw [← heq]
      exact hrightderiv n
    · exact (hd n t ⟨hlt, htn⟩).hasDerivWithinAt

private theorem infected_continuous (P : Params) {T p : ℝ} (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I) : ContinuousOn I (Ici 0) := by
  intro t ht
  have hnt : (⌊t / T⌋₊ : ℝ) * T ≤ t :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le))
  have htn : t < (⌊t / T⌋₊ + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  rcases eq_or_lt_of_le hnt with heq | hlt
  · rw [← heq]
    cases hn : ⌊t / T⌋₊ with
    | zero => simpa using h.right_I 0
    | succ n =>
      have hl := continuousWithinAt_Iio_iff_Iic.mp (h.pulse_I n)
      have hr := h.right_I (n + 1)
      push_cast at hr ⊢
      have hc := hl.union hr
      rw [Iic_union_Ici, continuousWithinAt_univ] at hc
      exact hc.continuousWithinAt
  · exact (h.hasDerivAt_I ⌊t / T⌋₊ t ⟨hlt, htn⟩).continuousAt.continuousWithinAt

private theorem susceptible_positive (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hT : 0 < T) (hp0 : 0 ≤ p) (hp : p < P.p₁ T)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I) (hS0 : 0 < S 0) :
    ∀ t, 0 ≤ t → 0 < S t := by
  obtain ⟨hwc, hwd⟩ := ratio_regular P hA hT hp0 hp h
  have hIc := infected_continuous P hT h
  set D := P.diseaseFree T p with hDdef
  set w : ℝ → ℝ := fun t => S t / D t with hw
  have hb := diseaseFree_bounds P hA hT hp0 hp
  have hpos : ∀ t, 0 < D t := fun t => (hb t).1.trans_le (hb t).2.1
  have hw0 : 0 < w 0 := div_pos hS0 (hpos 0)
  set v₀ := min (w 0) (1 / 2) with hv₀
  have hv₀pos : 0 < v₀ := lt_min hw0 (by norm_num)
  intro b hb0
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hIc.mono (show Icc 0 b ⊆ Ici 0 from fun t ht => ht.1))
  set M := max M₀ 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hIbound : ∀ t ∈ Icc 0 b, I t ≤ M := by
    intro t ht
    have hbabs : |I t| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ t ht
    exact (le_abs_self _).trans (hbabs.trans (le_max_left _ _))
  set c := P.β₀ * M + 1 with hc
  have hcpos : 0 < c := by positivity
  set v : ℝ → ℝ := fun t => v₀ * exp (-c * t) with hv
  have hvpos : ∀ t, 0 < v t := fun t => mul_pos hv₀pos (exp_pos _)
  have hvle : ∀ t, 0 ≤ t → v t ≤ 1 / 2 := by
    intro t ht
    have he : exp (-c * t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    calc v t ≤ v₀ * 1 := mul_le_mul_of_nonneg_left he hv₀pos.le
      _ = v₀ := mul_one _
      _ ≤ 1 / 2 := min_le_right _ _
  have hvd : ∀ t, HasDerivAt v (-c * v t) t := by
    intro t
    convert (((hasDerivAt_id t).const_mul (-c)).exp).const_mul v₀ using 1
    · ext x
      simp only [hv, id_eq, neg_mul]
    · change -c * (v₀ * exp (-c * t)) = _
      simp only [id_eq]
      ring
  have hcmp : ∀ t ∈ Icc 0 b, -w t ≤ -v t := by
    apply image_le_of_deriv_right_lt_deriv_boundary
      (hwc.neg.mono (show Icc 0 b ⊆ Ici 0 from fun t ht => ht.1))
      (fun t ht => (hwd t ht.1).neg)
    · simp only [hv, mul_zero, exp_zero, mul_one]
      exact neg_le_neg (min_le_left _ _)
    · intro t
      exact (hvd t).neg
    · intro t ht heq
      have hwv : w t = v t := neg_injective heq
      have hwpos : 0 < w t := hwv ▸ hvpos t
      have hwle : w t ≤ 1 / 2 := hwv ▸ hvle t ht.1
      have hgrow : 0 ≤ D t * w t * (1 - w t) :=
        mul_nonneg (mul_pos (hpos t) hwpos).le (by linarith)
      have hremove : P.β₀ * I t * w t ≤ P.β₀ * M * w t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hIbound t (Ico_subset_Icc_self ht)) hβ.le) hwpos.le
      change -(D t * w t * (1 - w t) - P.β₀ * I t * w t) < -(-c * v t)
      rw [← hwv]
      simp only [hc]
      nlinarith
  have hwpos : 0 < w b := (hvpos b).trans_le (neg_le_neg_iff.mp (hcmp b ⟨hb0, le_rfl⟩))
  have heq : S b = w b * D b := by
    change S b = S b / D b * D b
    exact (div_mul_cancel₀ _ (hpos b).ne').symm
  rw [heq]
  exact mul_pos hwpos (hpos b)

private theorem susceptible_eventually_ge (P : Params) {T p η : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hT : 0 < T) (hp0 : 0 ≤ p) (hp : p < P.p₁ T)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I) (hS0 : 0 < S 0)
    (hIlim : Tendsto I atTop (𝓝 0)) (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ t in atTop, -2 * P.A * η < S t - P.diseaseFree T p t := by
  obtain ⟨hwc, hwd⟩ := ratio_regular P hA hT hp0 hp h
  have hSpos := susceptible_positive P hA hβ hT hp0 hp h hS0
  set D := P.diseaseFree T p with hDdef
  set w : ℝ → ℝ := fun t => S t / D t with hw
  have hb := diseaseFree_bounds P hA hT hp0 hp
  set δ := P.fixedPoint T p with hδ
  have hδpos : 0 < δ := (hb 0).1
  have hpos : ∀ t, 0 < D t := fun t => hδpos.trans_le (hb t).2.1
  have hIevent : ∀ᶠ t in atTop, P.β₀ * I t < δ * η / 2 := by
    have hlim : Tendsto (fun t => P.β₀ * I t) atTop (𝓝 0) := by
      simpa using hIlim.const_mul P.β₀
    exact hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.mp hIevent
  set a := max a₀ 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have hIbound : ∀ t, a ≤ t → P.β₀ * I t < δ * η / 2 :=
    fun t ht => ha₀ t ((le_max_left _ _).trans ht)
  set K := 1 - η with hK
  have hKpos : 0 < K := sub_pos.mpr hη1
  set v₀ := min (w a) (K / 2) with hv₀
  have hv₀pos : 0 < v₀ := lt_min (div_pos (hSpos a ha0) (hpos a)) (by positivity)
  have hv₀le : v₀ ≤ K := (min_le_right _ _).trans (by linarith)
  set v : ℝ → ℝ := fun t => MathlibExt.Biology.Dynamics.Logistic.logistic
    (δ * K) K v₀ (t - a) with hv
  have hden : ∀ t, 0 < K + v₀ * (exp (δ * K * (t - a)) - 1) :=
    fun t => MathlibExt.Biology.Dynamics.Logistic.logistic_denom_pos hKpos hv₀pos (Or.inr hv₀le)
  have hvpos : ∀ t, 0 < v t := by
    intro t
    change 0 < K * v₀ * exp (δ * K * (t - a)) / (K + v₀ * (exp (δ * K * (t - a)) - 1))
    exact div_pos (by positivity) (hden t)
  have hvle : ∀ t, v t ≤ K := by
    intro t
    change K * v₀ * exp (δ * K * (t - a)) / (K + v₀ * (exp (δ * K * (t - a)) - 1)) ≤ K
    rw [div_le_iff₀ (hden t)]
    nlinarith
  have hva : v a = v₀ := by
    simp only [hv, sub_self, MathlibExt.Biology.Dynamics.Logistic.logistic_zero _ hKpos.ne']
  have hvd : ∀ t, HasDerivAt v (δ * v t * (K - v t)) t := by
    intro t
    have hd :=
      (MathlibExt.Biology.Dynamics.Logistic.hasDerivAt_logistic hKpos.ne' (hden t).ne').comp t
      ((hasDerivAt_id t).sub_const a)
    convert hd using 1
    · ext x
      rfl
    · change δ * v t * (K - v t) = δ * K * v t * (1 - v t / K) * 1
      field_simp [hKpos.ne']
  have hcmp : ∀ t, a ≤ t → v t ≤ w t := by
    intro b hbge
    have hcmp : ∀ t ∈ Icc a b, -w t ≤ -v t := by
      apply image_le_of_deriv_right_lt_deriv_boundary
        (hwc.neg.mono (show Icc a b ⊆ Ici 0 from fun t ht => ha0.trans ht.1))
        (fun t ht => (hwd t (ha0.trans ht.1)).neg)
      · rw [hva]
        exact neg_le_neg (min_le_left _ _)
      · intro t
        exact (hvd t).neg
      · intro t ht heq
        have hwv : w t = v t := neg_injective heq
        have hwpos : 0 < w t := hwv ▸ hvpos t
        have hwle : w t ≤ K := hwv ▸ hvle t
        have hgrow : δ * w t * (1 - w t) ≤ D t * w t * (1 - w t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb t).2.1 hwpos.le)
            (by simp only [hK] at hwle; linarith)
        have hremove := mul_lt_mul_of_pos_right (hIbound t ht.1) hwpos
        change -(D t * w t * (1 - w t) - P.β₀ * I t * w t) < -(δ * v t * (K - v t))
        rw [← hwv]
        simp only [hK]
        nlinarith [mul_pos hδpos hη, mul_pos (mul_pos hδpos hη) hwpos]
    exact neg_le_neg_iff.mp (hcmp b ⟨hbge, le_rfl⟩)
  have hvlim : Tendsto v atTop (𝓝 K) := by
    have hshift : Tendsto (fun t : ℝ => t - a) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-a) tendsto_id
    exact (MathlibExt.Biology.Dynamics.Logistic.tendsto_logistic_atTop
      (mul_pos hδpos hKpos) hv₀pos).comp hshift
  have hvlarge : ∀ᶠ t in atTop, 1 - 2 * η < v t :=
    hvlim.eventually (lt_mem_nhds (by simp only [hK]; linarith))
  filter_upwards [eventually_ge_atTop a, hvlarge] with t ht hvt
  have hwlarge : -2 * η < w t - 1 := by linarith [hcmp t ht]
  calc -2 * P.A * η = (-2 * η) * P.A := by ring
    _ ≤ (-2 * η) * D t := mul_le_mul_of_nonpos_left (hb t).2.2 (by linarith)
    _ < (w t - 1) * D t := mul_lt_mul_of_pos_right hwlarge (hpos t)
    _ = S t - D t := by
      change (S t / D t - 1) * D t = S t - D t
      field_simp [(hpos t).ne']

/-- **Theorem A (3): global convergence to the disease-free periodic solution.** For
`A, β₀, σ + g, T > 0`, `S_c < A` and `p₂(T) < p < p₁(T)`, every solution `(S, I)` that is
nonnegative on `[0, ∞)` and has `S(0) > 0` satisfies `S(t) - 𝒮(t) → 0` and `I(t) → 0` as `t → ∞`.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Theorem A (3), and
Section 9. -/
public theorem tendsto_diseaseFree_of_p₂_lt (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T)
    (hp₂ : P.p₂ T < p) (hp₁ : p < P.p₁ T) {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) :
    Tendsto (fun t => S t - P.diseaseFree T p t) atTop (𝓝 0) ∧ Tendsto I atTop (𝓝 0)
    := by
  have hp0 : 0 ≤ p := (P.p₂_pos hT hc).le.trans hp₂.le
  have hp1 : p < 1 := hp₁.trans P.p₁_lt_one
  have hMultiplier := ((Params.floquet_diseaseFree_lt_one_iff (P := P) hA hβ hσg hT hp0 hp1).mpr
    ⟨hp₂, hp₁⟩).2
  rw [Params.floquetInfected_diseaseFree (P := P) hA hT hp0 hp1,
    Real.exp_lt_one_iff] at hMultiplier
  obtain ⟨ε, hε, hmargin⟩ := exists_decay_margin hMultiplier hβ hT
  have hupper := susceptible_eventually_le P hA hβ.le hT hp0 hp₁ h hS hI hε
  have hIlim := infected_tendsto P hA hβ hT hp0 hp₁ h hI hupper hmargin
  refine ⟨?_, hIlim⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    set η := min (-a / (4 * P.A)) (1 / 2) with hη
    have hηpos : 0 < η := lt_min (div_pos (neg_pos.mpr ha) (by positivity)) (by norm_num)
    have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hηsmall : 2 * P.A * η < -a := by
      have hle : η * (4 * P.A) ≤ -a :=
        (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      nlinarith
    have hlow := susceptible_eventually_ge P hA hβ hT hp0 hp₁ h hS0 hIlim hηpos hη1
    filter_upwards [hlow] with t ht
    linarith
  · intro a ha
    exact susceptible_eventually_le P hA hβ.le hT hp0 hp₁ h hS hI ha

end Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt
