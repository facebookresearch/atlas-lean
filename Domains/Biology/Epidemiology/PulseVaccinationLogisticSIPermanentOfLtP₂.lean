/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

/-!
# Permanence below the transcritical curve

The theorem
`Domains.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂.permanent_of_lt_p₂`
states uniform eventual positive lower and upper bounds for both populations when
`A, β₀, σ + g, T > 0`, `S_c < A` and `0 < p < p₂(T)`.

## Main results

* `Domains.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂.permanent_of_lt_p₂`:
  permanence below the transcritical curve.

## References

* J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
  dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4 (Definition 3
  and Theorem A) and Sections 9–10.
-/

@[expose] public section

open Real Set Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace Domains.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂

private theorem margin_pos (P : Params) {T p : ℝ} (hT : 0 < T) (hp₂ : p < P.p₂ T) :
    0 < P.A - P.criticalLevel + log (1 - p) / T := by
  have hq : exp (-((P.A - P.criticalLevel) * T)) < 1 - p := by
    dsimp only [Params.p₂] at hp₂
    linarith
  have hl := log_lt_log (exp_pos _) hq
  rw [log_exp] at hl
  have := (lt_div_iff₀ hT).2 (show -(P.A - P.criticalLevel) * T < log (1 - p) by
    nlinarith)
  nlinarith

private noncomputable def repeller (P : Params) (S I : ℝ → ℝ) (t : ℝ) : ℝ :=
  log (S t) + log (I t) / P.β₀ - P.β₀ / (P.σ + P.g) * I t

private theorem repeller_jump (P : Params) {S I : ℝ → ℝ} {a L p : ℝ}
    (hS : S a = (1 - p) * L) (hL : 0 < L) (hp : p < 1) :
    repeller P S I a = log L + log (I a) / P.β₀ - P.β₀ / (P.σ + P.g) * I a +
      log (1 - p) := by
  dsimp [repeller]
  rw [hS, log_mul (sub_pos.2 hp).ne' hL.ne']
  ring

private theorem pulse_le_initial (T : ℝ) (hT : 0 < T) (f : ℝ → ℝ)
    (hc : ∀ n : ℕ, ContinuousOn f (Ico ((n : ℝ) * T) ((n + 1) * T)))
    (hd : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
      DifferentiableAt ℝ f t ∧ deriv f t ≤ 0)
    (hj : ∀ n : ℕ, ∃ L : ℝ, Tendsto f (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
      f ((n + 1) * T) ≤ L) :
    ∀ t, 0 ≤ t → f t ≤ f 0 := by
  have ha : ∀ n : ℕ, AntitoneOn f (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
    intro n
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _) (hc n)
    · rw [interior_Ico]
      exact fun t ht => (hd n t ht).1.differentiableWithinAt
    · simpa only [interior_Ico] using fun t ht => (hd n t ht).2
  have hs : ∀ n : ℕ, f ((n : ℝ) * T) ≤ f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n hn =>
      obtain ⟨L, hL, hjL⟩ := hj n
      have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
      have hlim : L ≤ f ((n : ℝ) * T) :=
        le_of_tendsto hL (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun t ht =>
          ha n ⟨le_rfl, hab⟩ (Ioo_subset_Ico_self ht) ht.1.le)
      simpa only [Nat.cast_add, Nat.cast_one] using hjL.trans (hlim.trans hn)
  intro t ht
  let n := ⌊t / T⌋₊
  have hn : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht hT.le))
  have hn' : t < (n + 1) * T := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t / T))
  exact (ha n ⟨le_rfl, hn.trans_lt hn'⟩ ⟨hn, hn'⟩ hn).trans (hs n)

private theorem continuousOn_piece (P : Params) {T p : ℝ} {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (n : ℕ) :
    ContinuousOn S (Ico ((n : ℝ) * T) ((n + 1) * T)) ∧
      ContinuousOn I (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
  constructor
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with he | he
    · rw [← he]
      exact (h.right_S n).mono Ico_subset_Ici_self
    · exact (h.hasDerivAt_S n t ⟨he, ht.2⟩).continuousAt.continuousWithinAt
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with he | he
    · rw [← he]
      exact (h.right_I n).mono Ico_subset_Ici_self
    · exact (h.hasDerivAt_I n t ⟨he, ht.2⟩).continuousAt.continuousWithinAt

private theorem population_envelope (P : Params) {T p : ℝ} (hT : 0 < T)
    (hσg : 0 < P.σ + P.g) (hp : 0 ≤ p) {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hS : ∀ t, 0 ≤ t → 0 ≤ S t) :
    ∀ t, 0 ≤ t →
      S t + I t ≤ (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g)) +
        (S 0 + I 0 - (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g))) *
          exp (-((P.σ + P.g) * t)) := by
  let B := (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g))
  let f := fun t => (S t + I t - B) * exp ((P.σ + P.g) * t)
  have hc : ∀ n : ℕ, ContinuousOn f (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
    intro n
    exact (((continuousOn_piece P h n).1.add (continuousOn_piece P h n).2).sub
      continuousOn_const).mul (Continuous.continuousOn (by fun_prop))
  have hd : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
      DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    intro n t ht
    have hder := (((h.hasDerivAt_S n t ht).add (h.hasDerivAt_I n t ht)).sub_const B).mul
      (((hasDerivAt_id t).const_mul (P.σ + P.g)).exp)
    change HasDerivAt f _ t at hder
    refine ⟨hder.differentiableAt, ?_⟩
    rw [hder.deriv]
    dsimp only [id_eq, Pi.add_apply]
    have hB : (P.σ + P.g) * B = (P.A + (P.σ + P.g)) ^ 2 / 4 := by
      dsimp [B]
      field_simp
    have hquad := sq_nonneg (S t - (P.A + (P.σ + P.g)) / 2)
    have he := exp_pos ((P.σ + P.g) * t)
    nlinarith
  have hj : ∀ n : ℕ, ∃ L : ℝ, Tendsto f (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
      f ((n + 1) * T) ≤ L := by
    intro n
    obtain ⟨L, hL, hSL⟩ := h.pulse_S n
    have hLI := h.pulse_I n
    have he : Tendsto (fun t => exp ((P.σ + P.g) * t))
        (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 (exp ((P.σ + P.g) * ((n + 1) * T)))) :=
      (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
    refine ⟨(L + I ((n + 1) * T) - B) * exp ((P.σ + P.g) * ((n + 1) * T)),
      (hL.add hLI).sub_const B |>.mul he, ?_⟩
    have hL0 : 0 ≤ L := ge_of_tendsto hL
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (show (n : ℝ) * T < (n + 1) * T by
        nlinarith)) fun t ht => hS t ((mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1.le))
    dsimp [f]
    rw [hSL]
    gcongr
    nlinarith
  intro t ht
  have hf := pulse_le_initial T hT f hc hd hj t ht
  have he := mul_le_mul_of_nonneg_right hf (exp_pos (-((P.σ + P.g) * t))).le
  dsimp [f] at he
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at he
  simp only [mul_zero, exp_zero, mul_one] at he
  linarith

private theorem positive_pulse (T q K : ℝ) (hT : 0 < T) (hq : 0 < q)
    (x : ℝ → ℝ) (hx0 : 0 < x 0)
    (hc : ∀ n : ℕ, ContinuousOn x (Ico ((n : ℝ) * T) ((n + 1) * T)))
    (hd : ∀ n : ℕ, ∀ t ∈ Ioo ((n : ℝ) * T) ((n + 1) * T),
      DifferentiableAt ℝ x t ∧ -K * x t ≤ deriv x t)
    (hj : ∀ n : ℕ, ∃ L : ℝ, Tendsto x (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 L) ∧
      x ((n + 1) * T) = q * L) : ∀ t, 0 ≤ t → 0 < x t := by
  let f := fun t => x t * exp (K * t)
  have hm : ∀ n : ℕ, MonotoneOn f (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
    intro n
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      ((hc n).mul (Continuous.continuousOn (by fun_prop)))
    · rw [interior_Ico]
      exact fun t ht => ((hd n t ht).1.mul (by fun_prop)).differentiableWithinAt
    · rw [interior_Ico]
      intro t ht
      have hh := (hd n t ht).1.hasDerivAt.mul (((hasDerivAt_id t).const_mul K).exp)
      change HasDerivAt f _ t at hh
      change 0 ≤ deriv f t
      rw [hh.deriv]
      dsimp only [id_eq]
      nlinarith [(hd n t ht).2, exp_pos (K * t)]
  have hs : ∀ n : ℕ, 0 < x ((n : ℝ) * T) := by
    intro n
    induction n with
    | zero => simpa using hx0
    | succ n hn =>
      obtain ⟨L, hL, hJ⟩ := hj n
      have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
      have he : Tendsto (fun t => exp (K * t)) (𝓝[<] (((n : ℝ) + 1) * T))
          (𝓝 (exp (K * ((n + 1) * T)))) :=
        (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
      have hle : f ((n : ℝ) * T) ≤ L * exp (K * ((n + 1) * T)) :=
        ge_of_tendsto (hL.mul he) (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab)
          fun t ht => hm n ⟨le_rfl, hab⟩ (Ioo_subset_Ico_self ht) ht.1.le)
      have hLpos : 0 < L := (mul_pos_iff_of_pos_right (exp_pos _)).1
        ((mul_pos hn (exp_pos _)).trans_le hle)
      simpa only [Nat.cast_add, Nat.cast_one] using (hJ ▸ mul_pos hq hLpos)
  intro t ht
  let n := ⌊t / T⌋₊
  have hn : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht hT.le))
  have hn' : t < (n + 1) * T := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t / T))
  exact (mul_pos_iff_of_pos_right (exp_pos _)).1
    ((mul_pos (hs n) (exp_pos _)).trans_le (hm n ⟨le_rfl, hn.trans_lt hn'⟩ ⟨hn, hn'⟩ hn))

private theorem positive_solution (P : Params) {T p : ℝ} (hA : 0 < P.A)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hT : 0 < T) (hp0 : 0 ≤ p)
    (hp1 : p < 1) {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    (∀ t, 0 ≤ t → 0 < S t) ∧ (∀ t, 0 ≤ t → 0 < I t) := by
  let B := (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g))
  let M := B + S 0 + I 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hbound : ∀ t, 0 ≤ t → S t ≤ M ∧ I t ≤ M := by
    intro t ht
    have hb := population_envelope P hT hσg hp0 h hS t ht
    have he0 := (exp_pos (-((P.σ + P.g) * t))).le
    have he1 : exp (-((P.σ + P.g) * t)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have hN : S t + I t ≤ M := by
      change S t + I t ≤ B + (S 0 + I 0 - B) * exp (-((P.σ + P.g) * t)) at hb
      dsimp [M]
      nlinarith
    constructor <;> linarith [hS t ht, hI t ht]
  let K := (1 + P.β₀) * M + (P.σ + P.g)
  have hK : P.σ + P.g ≤ K := by dsimp [K]; nlinarith
  constructor
  · apply positive_pulse T (1 - p) K hT (sub_pos.2 hp1) S hS0
      (fun n => (continuousOn_piece P h n).1) _ (h.pulse_S)
    intro n t ht
    have ht0 := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1.le
    have hd := h.hasDerivAt_S n t ht
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hb := hbound t ht0
    have hc : 0 ≤ P.A - S t - P.β₀ * I t + K := by
      dsimp [K]
      nlinarith
    nlinarith [mul_nonneg (hS t ht0) hc]
  · apply positive_pulse T 1 K hT zero_lt_one I hI0
      (fun n => (continuousOn_piece P h n).2) _
      (fun n => ⟨I ((n + 1) * T), h.pulse_I n, by simp⟩)
    intro n t ht
    have ht0 := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1.le
    have hd := h.hasDerivAt_I n t ht
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have : 0 ≤ P.β₀ * I t * S t :=
      mul_nonneg (mul_nonneg hβ.le (hI t ht0)) (hS t ht0)
    nlinarith [mul_nonneg (hI t ht0) (sub_nonneg.2 hK)]

private theorem right_deriv_solution (P : Params) {T p : ℝ} (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I) (n : ℕ) :
    HasDerivWithinAt S
      (S (n * T) * (P.A - S (n * T)) - P.β₀ * I (n * T) * S (n * T))
      (Ici (n * T)) (n * T) ∧
    HasDerivWithinAt I
      (P.β₀ * I (n * T) * S (n * T) - (P.σ + P.g) * I (n * T))
      (Ici (n * T)) (n * T) := by
  have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
  have hSr := (h.right_S n).mono Ioi_subset_Ici_self
  have hIr := (h.right_I n).mono Ioi_subset_Ici_self
  constructor
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (h.hasDerivAt_S n t ht).differentiableAt.differentiableWithinAt)
      ((h.right_S n).mono (fun _ ht => ht.1.le)) (Ioo_mem_nhdsGT hab)
    refine (((hSr.tendsto.mul (tendsto_const_nhds.sub hSr.tendsto)).sub
      ((hIr.tendsto.const_mul P.β₀).mul hSr.tendsto))).congr' ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hab)
      fun t ht => (h.hasDerivAt_S n t ht).deriv.symm
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (h.hasDerivAt_I n t ht).differentiableAt.differentiableWithinAt)
      ((h.right_I n).mono (fun _ ht => ht.1.le)) (Ioo_mem_nhdsGT hab)
    refine ((((hIr.tendsto.const_mul P.β₀).mul hSr.tendsto).sub
      (hIr.tendsto.const_mul (P.σ + P.g)))).congr' ?_
    exact Filter.eventually_of_mem (Ioo_mem_nhdsGT hab)
      fun t ht => (h.hasDerivAt_I n t ht).deriv.symm

private theorem lower_fence {f f' : ℝ → ℝ} {a b H k : ℝ} (hk : 0 < k)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hb : ∀ t ∈ Ico a b, f t ≤ H → 2 * k ≤ f' t) (hab : a ≤ b) :
    min (f a + k * (b - a)) H ≤ f b := by
  let m := min (f a + k * (b - a)) H
  have hbound := image_le_of_deriv_right_lt_deriv_boundary
    hc.neg (fun t ht => (hd t ht).neg)
    (B := fun t => -(m - k * (b - t))) (B' := fun _ => -k)
    (by have := min_le_left (f a + k * (b - a)) H; dsimp [m]; linarith)
    (fun t => by
      have hh := (((hasDerivAt_id t).const_sub b).const_mul k).const_sub m |>.neg
      simpa only [Pi.neg_def, id_eq, mul_one, neg_neg, mul_neg_one] using hh)
    (fun t ht he => by
      have hm := min_le_right (f a + k * (b - a)) H
      have hft : f t ≤ H := by dsimp [m] at he; nlinarith [ht.2]
      have hh := hb t ht hft
      linarith)
    (x := b) ⟨hab, le_rfl⟩
  dsimp at hbound
  linarith

private theorem eventual_upper (P : Params) {T p : ℝ} (hT : 0 < T)
    (hσg : 0 < P.σ + P.g) (hp : 0 ≤ p) {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hS : ∀ t, 0 ≤ t → 0 ≤ S t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) :
    ∀ᶠ t in atTop,
      S t ≤ (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g)) + 1 ∧
      I t ≤ (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g)) + 1 := by
  let B := (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g))
  have he : Tendsto (fun t => (S 0 + I 0 - B) * exp (-((P.σ + P.g) * t)))
      atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hσg)).const_mul (S 0 + I 0 - B)
  have he1 := he.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [he1, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  have hb := population_envelope P hT hσg hp h hS t ht0
  constructor <;> linarith [hS t ht0, hI t ht0]

private theorem small_product (P : Params) {S I : ℝ → ℝ} {t q M r : ℝ}
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) (hr : 0 < r)
    (hS : 0 < S t) (hI : 0 < I t) (hSM : S t ≤ M) (hIM : I t ≤ M)
    {z : ℝ} (hz : log (1 - q) ≤ z)
    (hW : repeller P S I t + z ≤
      log r + log r / P.β₀ - P.β₀ / (P.σ + P.g) * M + log (1 - q) - 1) :
    S t * I t ≤ r * M := by
  by_cases hSr : r ≤ S t
  · by_cases hIr : r ≤ I t
    · have hls := log_le_log hr hSr
      have hli := div_le_div_of_nonneg_right (log_le_log hr hIr) hβ.le
      have hmul := mul_le_mul_of_nonneg_left hIM (div_pos hβ hσg).le
      dsimp [repeller] at hW
      linarith
    · have := mul_le_mul_of_nonneg_left (le_of_not_ge hIr) hS.le
      nlinarith
  · have := mul_le_mul_of_nonneg_right (le_of_not_ge hSr) hI.le
    nlinarith

private theorem pulse_fence_eventual (T H k : ℝ) (hT : 0 < T) (hk : 0 < k)
    (f f' : ℕ → ℝ → ℝ) (a : ℕ)
    (hc : ∀ n, a ≤ n → ContinuousOn (f n) (Ico ((n : ℝ) * T) ((n + 1) * T)))
    (hd : ∀ n, a ≤ n → ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T),
      HasDerivWithinAt (f n) (f' n t) (Ici t) t)
    (hb : ∀ n, a ≤ n → ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T),
      f n t ≤ H → 2 * k ≤ f' n t)
    (hj : ∀ n, a ≤ n → Tendsto (f n) (𝓝[<] (((n : ℝ) + 1) * T))
      (𝓝 (f (n + 1) ((n + 1) * T)))) :
    ∀ᶠ t in atTop, H ≤ f ⌊t / T⌋₊ t := by
  have hseg : ∀ n, a ≤ n → ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T),
      min (f n (n * T) + k * (t - n * T)) H ≤ f n t := by
    intro n hn t ht
    exact lower_fence hk ((hc n hn).mono (fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩))
      (fun u hu => hd n hn u ⟨hu.1, hu.2.trans ht.2⟩)
      (fun u hu => hb n hn u ⟨hu.1, hu.2.trans ht.2⟩) ht.1
  have hstep : ∀ n, a ≤ n →
      min (f n (n * T) + k * T) H ≤ f (n + 1) ((n + 1) * T) := by
    intro n hn
    have hab : (n : ℝ) * T < (n + 1) * T := by nlinarith
    have hlim : Tendsto (fun t => min (f n (n * T) + k * (t - n * T)) H)
        (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 (min (f n (n * T) + k * T) H)) := by
      convert (Continuous.tendsto (by fun_prop : Continuous
        (fun t => min (f n (n * T) + k * (t - n * T)) H)) (((n : ℝ) + 1) * T)).mono_left
        nhdsWithin_le_nhds using 2
      congr 2
      ring
    exact le_of_tendsto_of_tendsto hlim (hj n hn)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun t ht =>
        hseg n hn t (Ioo_subset_Ico_self ht))
  let v := f a (a * T)
  have hseq : ∀ n : ℕ, min (v + n * k * T) H ≤ f (a + n) ((a + n) * T) := by
    intro n
    induction n with
    | zero => simp [v]
    | succ n hn =>
      have hs := hstep (a + n) (Nat.le_add_right a n)
      simp only [Nat.cast_add, Nat.add_assoc] at hs
      by_cases hv : v + n * k * T ≤ H
      · rw [min_eq_left hv] at hn
        have hm := min_le_min (show v + (n + 1) * k * T ≤
          f (a + n) ((a + n) * T) + k * T by nlinarith) (le_refl H)
        simpa only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, add_assoc] using hm.trans hs
      · have hh : H ≤ f (a + n) ((a + n) * T) := by
          simpa [min_eq_right (le_of_not_ge hv)] using hn
        rw [min_eq_right (show H ≤ f (a + n) ((a + n) * T) + k * T by
          nlinarith [mul_pos hk hT])] at hs
        simpa only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, add_assoc] using
          (min_le_right (v + ((n : ℝ) + 1) * k * T) H).trans hs
  obtain ⟨N, hN⟩ := exists_nat_gt ((H - v) / (k * T))
  have hN' : H ≤ v + N * k * T := by
    have hh := (div_lt_iff₀ (mul_pos hk hT)).1 hN
    nlinarith
  filter_upwards [eventually_ge_atTop (((a + N : ℕ) : ℝ) * T),
    eventually_ge_atTop (0 : ℝ)] with t ht ht0
  let n := ⌊t / T⌋₊
  have hn : a + N ≤ n := (Nat.le_floor_iff (div_nonneg ht0 hT.le)).2
    ((le_div_iff₀ hT).2 ht)
  have han : a ≤ n := by omega
  have hnode : H ≤ f n (n * T) := by
    have hs := hseq (n - a)
    have hcast : (N : ℝ) ≤ (n - a : ℕ) := by exact_mod_cast (show N ≤ n - a by omega)
    have hh : H ≤ v + (n - a : ℕ) * k * T := by nlinarith [mul_pos hk hT]
    rw [min_eq_right hh] at hs
    have he : (a : ℝ) + (n - a : ℕ) = n := by exact_mod_cast Nat.add_sub_of_le han
    simpa only [Nat.add_sub_of_le han, he] using hs
  have hn0 : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht0 hT.le))
  have hn1 : t < (n + 1) * T := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t / T))
  have hs := hseg n han t ⟨hn0, hn1⟩
  rwa [min_eq_right (show H ≤ f n (n * T) + k * (t - n * T) by nlinarith)] at hs

private noncomputable def corrected (P : Params) (T p : ℝ) (S I : ℝ → ℝ)
    (n : ℕ) (t : ℝ) : ℝ := repeller P S I t + log (1 - p) / T * (t - n * T)

private theorem corrected_continuous (P : Params) {T p : ℝ} (hT : 0 < T)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 < S t) (hI : ∀ t, 0 ≤ t → 0 < I t) (n : ℕ) :
    ContinuousOn (corrected P T p S I n) (Ico ((n : ℝ) * T) ((n + 1) * T)) := by
  have ht0 : ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T), 0 ≤ t :=
    fun t ht => (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1
  exact ((((continuousOn_piece P h n).1.log (fun t ht => (hS t (ht0 t ht)).ne')).add
    (((continuousOn_piece P h n).2.log (fun t ht => (hI t (ht0 t ht)).ne')).div_const P.β₀)).sub
    ((continuousOn_piece P h n).2.const_mul (P.β₀ / (P.σ + P.g)))).add
    (Continuous.continuousOn (by fun_prop))

private theorem corrected_deriv (P : Params) {T p : ℝ} (hT : 0 < T)
    (hβ : 0 < P.β₀) (hσg : 0 < P.σ + P.g) {S I : ℝ → ℝ}
    (h : P.IsSolution T p S I) (hS : ∀ t, 0 ≤ t → 0 < S t)
    (hI : ∀ t, 0 ≤ t → 0 < I t) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ico ((n : ℝ) * T) ((n + 1) * T)) :
    HasDerivWithinAt (corrected P T p S I n)
      (P.A - P.criticalLevel + log (1 - p) / T -
        P.β₀ ^ 2 / (P.σ + P.g) * S t * I t) (Ici t) t := by
  have hSd : HasDerivWithinAt S (S t * (P.A - S t) - P.β₀ * I t * S t) (Ici t) t := by
    rcases eq_or_lt_of_le ht.1 with he | he
    · subst t
      exact (right_deriv_solution P hT h n).1
    · exact (h.hasDerivAt_S n t ⟨he, ht.2⟩).hasDerivWithinAt
  have hId : HasDerivWithinAt I (P.β₀ * I t * S t - (P.σ + P.g) * I t) (Ici t) t := by
    rcases eq_or_lt_of_le ht.1 with he | he
    · subst t
      exact (right_deriv_solution P hT h n).2
    · exact (h.hasDerivAt_I n t ⟨he, ht.2⟩).hasDerivWithinAt
  have ht0 := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1
  have hd := (((hSd.log (hS t ht0).ne').add ((hId.log (hI t ht0).ne').div_const P.β₀)).sub
    (hId.const_mul (P.β₀ / (P.σ + P.g)))).add
    (((hasDerivWithinAt_id t (Ici t)).sub_const (n * T)).const_mul (log (1 - p) / T))
  unfold corrected repeller
  convert hd using 1
  · funext u
    dsimp
  · dsimp only [Params.criticalLevel]
    field_simp [(hS t ht0).ne', (hI t ht0).ne']
    ring

private theorem corrected_pulse (P : Params) {T p : ℝ} (hT : 0 < T) (hp1 : p < 1)
    {S I : ℝ → ℝ} (h : P.IsSolution T p S I)
    (hS : ∀ t, 0 ≤ t → 0 < S t) (hI : ∀ t, 0 ≤ t → 0 < I t) (n : ℕ) :
    Tendsto (corrected P T p S I n) (𝓝[<] (((n : ℝ) + 1) * T))
      (𝓝 (corrected P T p S I (n + 1) ((n + 1) * T))) := by
  obtain ⟨L, hL, hSL⟩ := h.pulse_S n
  have hb0 : 0 ≤ ((n : ℝ) + 1) * T := by positivity
  have hLpos : 0 < L := (mul_pos_iff_of_pos_left (sub_pos.2 hp1)).1
    (hSL ▸ hS ((n + 1) * T) hb0)
  have hIp := (hI ((n + 1) * T) hb0).ne'
  have hl := ((hL.log hLpos.ne').add ((h.pulse_I n).log hIp |>.div_const P.β₀)).sub
    ((h.pulse_I n).const_mul (P.β₀ / (P.σ + P.g)))
  have hc : Tendsto (fun t => log (1 - p) / T * (t - n * T))
      (𝓝[<] (((n : ℝ) + 1) * T)) (𝓝 (log (1 - p))) := by
    convert (Continuous.tendsto (by fun_prop : Continuous
      (fun t => log (1 - p) / T * (t - n * T))) (((n : ℝ) + 1) * T)).mono_left
      nhdsWithin_le_nhds using 2
    field_simp
    ring
  have hlim := hl.add hc
  have he : corrected P T p S I (n + 1) ((n + 1) * T) =
      log L + log (I ((n + 1) * T)) / P.β₀ - P.β₀ / (P.σ + P.g) * I ((n + 1) * T) +
        log (1 - p) := by
    simp only [corrected, Nat.cast_add, Nat.cast_one, sub_self, mul_zero, add_zero]
    exact repeller_jump P hSL hLpos hp1
  rw [he]
  exact hlim

/-- **Theorem A (4): permanence below the transcritical curve.** For
$A, \beta_0, \sigma + g, T > 0$, $S_c < A$ and $0 < p < p_2(T)$, where
$S_c = (\sigma + g)/\beta_0$ and $p_2(T) = 1 - e^{-(A - S_c) T}$, there are constants $c_1 > 0$,
$c_2 > 0$, $C_1$ and $C_2$ such that every solution $(S, I)$ of the pulse-vaccinated SI model
that is nonnegative on $[0, \infty)$ and has $S(0) > 0$ and $I(0) > 0$ eventually satisfies
$c_1 \le S(t) \le C_1$ and $c_2 \le I(t) \le C_2$; the time from which these bounds hold may
depend on the solution. Here a solution satisfies $S' = S (A - S) - \beta_0 I S$ and
$I' = \beta_0 I S - (\sigma + g) I$ on every interval $(nT, (n + 1) T)$, $n \ge 0$, is
right-continuous at every $nT$, $n \ge 0$, and at every $(n + 1) T$ the susceptibles have a left
limit $S((n + 1) T^-)$ with $S((n + 1) T) = (1 - p) S((n + 1) T^-)$, while the infected are
left-continuous there.

Source: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "Pulse vaccination in a SIR model: global
dynamics, bifurcations and seasonality", arXiv:2312.02306v2 (2024), Section 3.4, Definition 3 (2)
and Theorem A (4), and Section 10. The source states it under its standing assumptions
$A \le 1$, $S(t) \le A$ and $S + I + R = 1$ (Section 3.2, (C2)–(C3)); it does not state the case
without them. -/
public theorem permanent_of_lt_p₂ (P : Params) {T p : ℝ} (hA : 0 < P.A) (hβ : 0 < P.β₀)
    (hσg : 0 < P.σ + P.g) (hc : P.criticalLevel < P.A) (hT : 0 < T) (hp0 : 0 < p)
    (hp₂ : p < P.p₂ T) :
    ∃ c₁ c₂ C₁ C₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ S I : ℝ → ℝ, P.IsSolution T p S I →
      (∀ t, 0 ≤ t → 0 ≤ S t) → (∀ t, 0 ≤ t → 0 ≤ I t) → 0 < S 0 → 0 < I 0 →
        ∀ᶠ t in atTop, c₁ ≤ S t ∧ S t ≤ C₁ ∧ c₂ ≤ I t ∧ I t ≤ C₂
    := by
  let M := (P.A + (P.σ + P.g)) ^ 2 / (4 * (P.σ + P.g)) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hp1 : p < 1 := by
    have hpc := P.p₂_pos hT hc
    have hlt := P.p₂_lt_p₁ hT (div_pos hσg hβ)
    have hlt1 := P.p₁_lt_one (T := T)
    linarith
  let η := P.A - P.criticalLevel + log (1 - p) / T
  have hη : 0 < η := margin_pos P hT hp₂
  let κ := P.β₀ ^ 2 / (P.σ + P.g)
  have hκ : 0 < κ := div_pos (pow_pos hβ _) hσg
  let r := η / (2 * κ * M)
  have hr : 0 < r := div_pos hη (by positivity)
  have hκr : κ * r * M = η / 2 := by
    dsimp [r]
    field_simp
  let H := log r + log r / P.β₀ - P.β₀ / (P.σ + P.g) * M + log (1 - p) - 1
  refine ⟨exp (H - log M / P.β₀), exp (P.β₀ * (H - log M)), M, M,
    exp_pos _, exp_pos _, ?_⟩
  intro S I h hS hI hS0 hI0
  obtain ⟨hSp, hIp⟩ := positive_solution P hA hβ hσg hT hp0.le hp1 h hS hI hS0 hI0
  have hu := eventual_upper P hT hσg hp0.le h hS hI
  obtain ⟨u, hu⟩ := eventually_atTop.1 hu
  obtain ⟨a, ha⟩ := exists_nat_gt (max 0 u / T)
  have hau : u ≤ (a : ℝ) * T := by
    have hh := (div_lt_iff₀ hT).1 ha
    linarith [le_max_right (0 : ℝ) u]
  have hbnd : ∀ n : ℕ, a ≤ n → ∀ t ∈ Ico ((n : ℝ) * T) ((n + 1) * T),
      S t ≤ M ∧ I t ≤ M := by
    intro n hn t ht
    have hna : (a : ℝ) ≤ n := by exact_mod_cast hn
    exact hu t (hau.trans ((mul_le_mul_of_nonneg_right hna hT.le).trans ht.1))
  have hq : log (1 - p) ≤ 0 := log_nonpos (sub_nonneg.2 hp1.le) (by linarith)
  have hqT : log (1 - p) / T ≤ 0 := div_nonpos_of_nonpos_of_nonneg hq hT.le
  let f := corrected P T p S I
  let f' := fun (_ : ℕ) t => η - κ * S t * I t
  have hfloor := pulse_fence_eventual T H (η / 4) hT (by positivity) f f' a
    (fun n _ => corrected_continuous P hT h hSp hIp n)
    (fun n _ t ht => corrected_deriv P hT hβ hσg h hSp hIp n ht)
    (fun n hn t ht hw => by
      have ht0 := (mul_nonneg (Nat.cast_nonneg n) hT.le).trans ht.1
      have hz : log (1 - p) ≤ log (1 - p) / T * (t - n * T) := by
        calc log (1 - p) = log (1 - p) / T * T := (div_mul_cancel₀ _ hT.ne').symm
          _ ≤ log (1 - p) / T * (t - n * T) :=
            mul_le_mul_of_nonpos_left (by linarith [ht.2]) hqT
      have hsmall := small_product P hβ hσg hr (hSp t ht0) (hIp t ht0)
        (hbnd n hn t ht).1 (hbnd n hn t ht).2 hz hw
      have hm := mul_le_mul_of_nonneg_left hsmall hκ.le
      dsimp [f']
      nlinarith [hκr])
    (fun n _ => corrected_pulse P hT hp1 h hSp hIp n)
  filter_upwards [hfloor, eventual_upper P hT hσg hp0.le h hS hI,
    eventually_ge_atTop (0 : ℝ)] with t ht hb ht0
  have hspos := hSp t ht0
  have hipos := hIp t ht0
  have hn : (⌊t / T⌋₊ : ℝ) * T ≤ t :=
    (le_div_iff₀ hT).1 (Nat.floor_le (div_nonneg ht0 hT.le))
  have hz : log (1 - p) / T * (t - (⌊t / T⌋₊ : ℝ) * T) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hqT (sub_nonneg.2 hn)
  have hmul : 0 ≤ P.β₀ / (P.σ + P.g) * I t :=
    mul_nonneg (div_pos hβ hσg).le hipos.le
  have hlog : H ≤ log (S t) + log (I t) / P.β₀ := by
    dsimp [f, corrected, repeller] at ht
    linarith
  have hls := log_le_log hspos hb.1
  have hli := div_le_div_of_nonneg_right (log_le_log hipos hb.2) hβ.le
  have hSlo : exp (H - log M / P.β₀) ≤ S t := by
    rw [← exp_log hspos, exp_le_exp]
    linarith
  have hIlo : exp (P.β₀ * (H - log M)) ≤ I t := by
    rw [← exp_log hipos, exp_le_exp]
    have hh := (le_div_iff₀ hβ).1 (show H - log M ≤ log (I t) / P.β₀ by linarith)
    nlinarith
  exact ⟨hSlo, hb.1, hIlo, hb.2⟩

end Domains.Biology.Epidemiology.PulseVaccinationLogisticSIPermanentOfLtP₂
