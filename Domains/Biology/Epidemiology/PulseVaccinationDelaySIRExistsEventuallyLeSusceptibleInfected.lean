/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Permanence in an SIR model with pulse vaccination and distributed delay

The susceptible and infected fractions eventually have a common positive lower bound under
the hypotheses of Gao, Teng, Nieto and Torres, *Analysis of an SIR epidemic model with pulse
vaccination and distributed time delay* (2007), Section 3, Theorem 3, doi:10.1155/2007/64870.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted

open Filter Set
open Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
open Real MeasureTheory
open scoped Topology
open MathlibExt.Analysis.ODE.ImpulsiveLinear

private theorem exists_pulse_piece {τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    ∃ k : ℕ, t ∈ Ioc (k * τ) ((k + 1) * τ) := by
  have hpos : 0 < t / τ := div_pos ht hτ
  have hn : 1 ≤ ⌈t / τ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by simp [Nat.ceil_eq_zero]; linarith)
  have h₁ := Nat.le_ceil (t / τ)
  have h₂ := Nat.ceil_lt_add_one hpos.le
  refine ⟨⌈t / τ⌉₊ - 1, ?_, ?_⟩
  · rw [Nat.cast_sub hn]
    exact (lt_div_iff₀ hτ).mp (by push_cast; linarith)
  · rw [Nat.cast_sub hn]
    exact (div_le_iff₀ hτ).mp (by push_cast; linarith)

-- A bound propagates through a finite interval if the derivative is nonpositive
-- between pulses and the right limits preserve the bound.
private theorem le_of_pulse_bounds {τ a b L : ℝ} (hτ : 0 < τ) (ha : 0 ≤ a)
    {g g' : ℝ → ℝ} {r : ℕ → ℝ}
    (hd : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), HasDerivAt g (g' t) t)
    (hle : ∀ k : ℕ, ∀ t ∈ Ioo (k * τ) ((k + 1) * τ), a < t → t < b → g' t ≤ 0)
    (hleft : ∀ k : ℕ, ContinuousWithinAt g (Iic ((k + 1) * τ)) ((k + 1) * τ))
    (hjump : ∀ k : ℕ, Tendsto g (𝓝[>] (k * τ)) (𝓝 (r k)))
    (hr : ∀ k : ℕ, r k ≤ max (g (k * τ)) L) (hga : g a ≤ L) :
    ∀ t ∈ Icc a b, g t ≤ L := by
  have hstep : ∀ j : ℕ, ∀ u ∈ Ioc (j * τ) ((j + 1) * τ),
      a < u → u ≤ b → (a ≤ j * τ → g (j * τ) ≤ L) → g u ≤ L := by
    intro j u hu hau hub hj
    let c := max a ((j : ℝ) * τ)
    have hcu : c < u := max_lt hau hu.1
    have hanti : AntitoneOn g (Ioc c u) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc c u)
      · intro x hx
        have hxj : (j : ℝ) * τ < x := (le_max_right _ _).trans_lt hx.1
        rcases eq_or_lt_of_le (hx.2.trans hu.2) with heq | hlt
        · rw [heq]
          exact (hleft j).mono (fun y hy => hy.2.trans hu.2)
        · exact (hd j x ⟨hxj, hlt⟩).continuousAt.continuousWithinAt
      · rw [interior_Ioc]
        intro x hx
        exact (hd j x ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le hu.2⟩)
          |>.differentiableAt.differentiableWithinAt
      · rw [interior_Ioc]
        intro x hx
        have hxj : x ∈ Ioo (j * τ) ((j + 1) * τ) :=
          ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le hu.2⟩
        rw [(hd j x hxj).deriv]
        exact hle j x hxj ((le_max_left _ _).trans_lt hx.1) (hx.2.trans_le hub)
    have hlim : ∀ z, Tendsto g (𝓝[>] c) (𝓝 z) → g u ≤ z := by
      intro z hz
      apply ge_of_tendsto hz
      filter_upwards [Ioo_mem_nhdsGT hcu] with x hx
      exact hanti ⟨hx.1, hx.2.le⟩ ⟨hcu, le_rfl⟩ hx.2.le
    by_cases h : a ≤ j * τ
    · simp only [c, max_eq_right h] at hlim
      exact (hlim _ (hjump j)).trans ((hr j).trans (max_le (hj h) le_rfl))
    · have h' := lt_of_not_ge h
      simp only [c, max_eq_left h'.le] at hlim
      exact (hlim _ ((hd j a ⟨h', hau.trans_le hu.2⟩).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).trans hga
  have hpiece : ∀ k : ℕ, ∀ t ∈ Ioc (k * τ) ((k + 1) * τ),
      a ≤ t → t ≤ b → g t ≤ L := by
    intro k
    induction k with
    | zero =>
      intro t ht hat htb
      rcases eq_or_lt_of_le hat with rfl | hat
      · exact hga
      · refine hstep 0 t ht hat htb fun h => ?_
        have hk : ((0 : ℕ) : ℝ) * τ ≤ a := by simpa using ha
        exact (le_antisymm h hk) ▸ hga
    | succ k ih =>
      intro t ht hat htb
      rcases eq_or_lt_of_le hat with rfl | hat
      · exact hga
      · refine hstep (k + 1) t ht hat htb fun h => ?_
        have hk : ((k + 1 : ℕ) : ℝ) * τ ∈ Ioc (k * τ) ((k + 1) * τ) := by
          push_cast
          exact ⟨by linarith, le_rfl⟩
        exact ih _ hk h (ht.1.le.trans htb)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact hga
  · obtain ⟨k, hk⟩ := exists_pulse_piece hτ (ha.trans_lt hat)
    exact hpiece k t hk ht.1 ht.2

variable {p : Params} {S I : ℝ → ℝ}

private theorem susceptible_measurable (hp : p.Admissible) (hsol : p.IsSolution S I) :
    Measurable (fun t => S (max t (-p.h))) := by
  let pulses : Set ℝ := range fun k : ℕ => (k : ℝ) * p.τ
  refine ContinuousOn.measurable_of_countable_compl (s := pulsesᶜ) ?_ ?_
  swap
  · simpa [pulses] using (countable_range fun k : ℕ => (k : ℝ) * p.τ)
  intro t ht
  have ht0 : t ≠ 0 := fun h => ht ⟨0, by simp [h]⟩
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have hc : ContinuousOn (fun x => S (max x (-p.h))) (Iic 0) :=
      hsol.continuousOn_S.comp (by fun_prop) fun x hx =>
        ⟨le_max_right _ _, max_le hx (neg_nonpos.mpr hp.h_pos.le)⟩
    exact (hc.continuousAt (Iic_mem_nhds hneg)).continuousWithinAt
  · obtain ⟨k, hk⟩ := exists_pulse_piece hp.τ_pos hpos
    have hkt : t < ((k : ℝ) + 1) * p.τ := lt_of_le_of_ne hk.2 fun heq =>
      ht ⟨k + 1, by push_cast; exact heq.symm⟩
    have hc := (hsol.hasDerivAt_S k t ⟨hk.1, hkt⟩).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply hc.congr
    filter_upwards [Ioi_mem_nhds (show -p.h < t by linarith [hp.h_pos])] with x hx
    rw [max_eq_left (le_of_lt (mem_Ioi.mp hx))]

private theorem incidence_integrable (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => p.f s * S (t - s) * I (t - s) * exp (-p.μ * s)) volume 0 p.h := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hp.h_pos.le]
  have hIf : Continuous fun x => I (max x (-p.h)) :=
    continuousOn_univ.mp (hsol.continuousOn_I.comp (by fun_prop) fun x _ => le_max_right x _)
  have hc : Measurable (fun s : ℝ => t - s) :=
    (by fun_prop : Continuous fun s : ℝ => t - s).measurable
  let v := fun s => S (max (t - s) (-p.h)) * I (max (t - s) (-p.h)) * exp (-p.μ * s)
  have hv : Measurable v :=
    (((susceptible_measurable hp hsol).comp hc).mul (hIf.measurable.comp hc)).mul
      (by fun_prop : Continuous fun s : ℝ => exp (-p.μ * s)).measurable
  have hf := (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.h_pos.le).mp
    hp.kernel.intervalIntegrable
  have hm : ∀ᵐ s ∂volume.restrict (Ioc 0 p.h), s ∈ Ioc 0 p.h :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ s ∂volume.restrict (Ioc 0 p.h), ‖v s‖ ≤ 1 := by
    filter_upwards [hm] with s hs
    have h₁ := hS _ (le_max_right (t - s) (-p.h))
    have h₂ := hI _ (le_max_right (t - s) (-p.h))
    have he : exp (-p.μ * s) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.μ_pos.le) hs.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg h₁.1 h₂.1) (exp_pos _).le)]
    calc
      _ ≤ S (max (t - s) (-p.h)) * I (max (t - s) (-p.h)) :=
        mul_le_of_le_one_right (mul_nonneg h₁.1 h₂.1) he
      _ ≤ S (max (t - s) (-p.h)) := mul_le_of_le_one_right h₁.1 h₂.2
      _ ≤ 1 := h₁.2
  refine (hf.bdd_mul hv.aestronglyMeasurable hb).congr ?_
  filter_upwards [hm] with s hs
  have hts : -p.h ≤ t - s := by linarith [hs.2]
  simp only [v, max_eq_left hts]
  ring

private theorem incidence_nonneg (hp : p.Admissible)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ p.incidence S I t := by
  refine mul_nonneg hp.R₀_pos.le (intervalIntegral.integral_nonneg hp.h_pos.le fun s hs => ?_)
  have hts : -p.h ≤ t - s := by linarith [hs.2]
  exact mul_nonneg (mul_nonneg (mul_nonneg (hp.kernel.nonneg s hs) (hS _ hts).1)
    (hI _ hts).1) (exp_pos _).le

private theorem incidence_le_const (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hIq : ∀ s ∈ Icc 0 p.h, I (t - s) ≤ q) :
    p.incidence S I t ≤ p.R₀ * q := by
  rw [Params.incidence]
  apply mul_le_mul_of_nonneg_left _ hp.R₀_pos.le
  calc
    _ ≤ ∫ s in 0..p.h, p.f s * q := by
      refine intervalIntegral.integral_mono_on hp.h_pos.le (incidence_integrable hp hsol hS hI ht)
        (hp.kernel.intervalIntegrable.mul_const q) fun s hs => ?_
      have hts : -p.h ≤ t - s := by linarith [hs.2]
      have hf := hp.kernel.nonneg s hs
      have h₁ := hS _ hts
      have h₂ := (hI _ hts).1
      have he : exp (-p.μ * s) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.μ_pos.le) hs.1)
      calc
        p.f s * S (t - s) * I (t - s) * exp (-p.μ * s) ≤ p.f s * 1 * q * 1 := by
          have h₂' := hIq s hs
          gcongr
          exact h₁.2
        _ = p.f s * q := by ring
    _ = q := by rw [intervalIntegral.integral_mul_const, hp.kernel.integral_eq_one, one_mul]

private theorem incidence_ge_const (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {σ m t : ℝ} (hσ : 0 ≤ σ) (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hSσ : ∀ s ∈ Icc 0 p.h, σ ≤ S (t - s)) (hIm : ∀ s ∈ Icc 0 p.h, m ≤ I (t - s)) :
    (p.R₀ * exp (-p.μ * p.h) * σ) * m ≤ p.incidence S I t := by
  rw [Params.incidence, show p.R₀ * exp (-p.μ * p.h) * σ * m =
    p.R₀ * (σ * m * exp (-p.μ * p.h)) by ring]
  apply mul_le_mul_of_nonneg_left _ hp.R₀_pos.le
  calc
    _ = ∫ s in 0..p.h, p.f s * (σ * m * exp (-p.μ * p.h)) := by
      rw [intervalIntegral.integral_mul_const, hp.kernel.integral_eq_one, one_mul]
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hp.h_pos.le
        (hp.kernel.intervalIntegrable.mul_const _) (incidence_integrable hp hsol hS hI ht)
        fun s hs => ?_
      have hf := hp.kernel.nonneg s hs
      have hs' := hSσ s hs
      have hi' := hIm s hs
      have he := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2 (neg_nonpos.mpr hp.μ_pos.le))
      have hS₀ := hσ.trans hs'
      have hI₀ := hm.trans hi'
      rw [← mul_assoc, ← mul_assoc]
      gcongr

private theorem infected_compare (hp : p.Admissible) (hsol : p.IsSolution S I)
    {y y' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hle : ∀ t ∈ Ioo a b, y' t + y t ≤ p.incidence S I t) :
    ∀ t ∈ Icc a b, (y t - I t) * exp (t - a) ≤ y a - I a := by
  let G := fun t => (y t - I t) * exp (t - a)
  have hGat : ∀ t, 0 ≤ t → ContinuousAt G t := by
    intro t ht
    have hyc := (hy t).continuousAt
    have hIc := hsol.continuousOn_I.continuousAt (Ici_mem_nhds (by linarith [hp.h_pos]))
    exact (hyc.sub hIc).mul (by fun_prop)
  refine le_of_pulse_bounds (g := G) (r := fun k => G (k * p.τ))
    (g' := fun t => (y' t + y t - p.incidence S I t) * exp (t - a)) hp.τ_pos ha
    (fun k t ht => ?_) (fun _ t _ hta htb => ?_) (fun k => ?_) (fun k => ?_)
    (fun _ => le_max_left _ _) (by simp [G])
  · have hd := ((hy t).sub (hsol.hasDerivAt_I k t ht)).mul (((hasDerivAt_id' t).sub_const a).exp)
    exact hd.congr_deriv (by simp only [Pi.sub_apply]; ring)
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ⟨hta, htb⟩)) (exp_pos _).le
  · exact (hGat _ (mul_nonneg (by positivity) hp.τ_pos.le)).continuousWithinAt
  · exact (hGat _ (mul_nonneg (by positivity) hp.τ_pos.le)).tendsto.mono_left nhdsWithin_le_nhds

private theorem infected_decay_bound (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) : I a * exp (-(t - a)) ≤ I t := by
  have h := infected_compare hp hsol (y := fun x => I a * exp (-(x - a)))
    (y' := fun x => -(I a * exp (-(x - a)))) (a := a) (b := t) ha
    (fun x => ((((hasDerivAt_id' x).sub_const a).neg.exp).const_mul (I a)).congr_deriv (by
      simp only [Pi.neg_apply]
      ring))
    (fun x hx => by simpa using incidence_nonneg hp hS hI (ha.trans hx.1.le)) t ⟨hat, le_rfl⟩
  have hz : (I a * exp (-(t - a)) - I t) * exp (t - a) ≤ 0 := by simpa using h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hz (exp_pos _))

-- A sufficiently long interval of low infection lets the susceptible fraction recover.
private theorem susceptible_recovery (hp : p.Admissible) (hμ : p.R₀ < p.μ)
    (hsol : p.IsSolution S I) (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1)
    (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {q D a b : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1) (hD : 0 ≤ D)
    (he : exp (-p.μ * D) ≤ q) (ha : 0 ≤ a) (hIq : ∀ t ∈ Icc a b, I t ≤ q) :
    ∀ t ∈ Icc (a + p.h + D) b, fixedPoint p.μ p.μ p.θ p.τ - 2 * q ≤ S t := by
  let u := a + p.h
  let U := periodicSolution (p.μ - p.R₀ * q) p.μ p.θ p.τ
  let G := fun t => (U t - S t) * exp (p.μ * (t - u))
  have hu : 0 ≤ u := by dsimp [u]; linarith [hp.h_pos]
  have h₀ : 0 ≤ p.μ - p.R₀ * q := by
    have := mul_le_of_le_one_right hp.R₀_pos.le hq₁
    linarith
  have hUb : ∀ t, U t ≤ 1 := fun t => by
    refine (periodicSolution_le_periodicMax h₀ hp.μ_pos hp.τ_pos hp.θ_pos.le t).trans
      ((periodicMax_le h₀ hp.μ_pos hp.τ_pos hp.θ_pos.le).trans ?_)
    exact (div_le_one hp.μ_pos).mpr (sub_le_self _ (mul_nonneg hp.R₀_pos.le hq))
  have hU := isSolution_periodicSolution (a := p.μ - p.R₀ * q)
    hp.μ_pos hp.τ_pos hp.θ_pos.le
  have hG : ∀ t ∈ Icc u b, G t ≤ 1 := by
    refine le_of_pulse_bounds (g := G)
      (g' := fun t => (p.incidence S I t - p.R₀ * q) * exp (p.μ * (t - u)))
      (r := fun k => (1 - p.θ) * G (k * p.τ)) hp.τ_pos hu
      (fun k t ht => ?_) (fun k t ht hut htb => ?_) (fun k => ?_) (fun k => ?_)
      (fun k => ?_) ?_
    · have hx := (hU.hasDerivAt k t ht).sub (hsol.hasDerivAt_S k t ht)
      exact (hx.mul (((hasDerivAt_id' t).sub_const u).const_mul p.μ).exp).congr_deriv
        (by dsimp [U]; ring)
    · apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
      refine sub_nonpos.mpr (incidence_le_const hp hsol hS hI hq (hu.trans hut.le) ?_)
      intro s hs
      exact hIq _ ⟨by dsimp [u] at hut; linarith [hs.2], by linarith [hs.1]⟩
    · exact ((hU.pulsed.left k).sub (hsol.pulsed.left k)).mul
        (by fun_prop : Continuous fun t => exp (p.μ * (t - u))).continuousWithinAt
    · have heq : (1 - p.θ) * G (k * p.τ) =
          ((1 - p.θ) * U (k * p.τ) - (1 - p.θ) * S (k * p.τ)) *
            exp (p.μ * (k * p.τ - u)) := by dsimp [G]; ring
      rw [heq]
      exact ((hU.pulsed.jump k).sub (hsol.pulsed.jump k)).mul
        (((by fun_prop : Continuous fun t => exp (p.μ * (t - u))).tendsto _).mono_left
          nhdsWithin_le_nhds)
    · rcases le_total (G (k * p.τ)) 0 with hk | hk
      · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.θ_lt_one.le) hk).trans
          (zero_le_one.trans (le_max_right _ _))
      · exact (mul_le_of_le_one_left hk (by linarith [hp.θ_pos])).trans (le_max_left _ _)
    · simp only [G, sub_self, mul_zero, exp_zero, mul_one]
      exact (sub_le_self _ (hS _ (by linarith [hp.h_pos])).1).trans (hUb _)
  intro t ht
  have hut : u ≤ t := by dsimp [u]; linarith [ht.1]
  have hg := hG t ⟨hut, ht.2⟩
  change (U t - S t) * exp (p.μ * (t - u)) ≤ 1 at hg
  have hexp : exp (-p.μ * (t - u)) ≤ q := by
    refine (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hp.μ_pos.le))).trans he
    dsimp [u]
    linarith [ht.1]
  have hUS : U t - S t ≤ q := by
    apply le_trans ((le_div_iff₀ (exp_pos _)).mpr hg)
    rw [one_div, ← exp_neg]
    simpa only [neg_mul] using hexp
  have hUeq : U t = ((p.μ - p.R₀ * q) / p.μ) * p.periodicSusceptible t := by
    rw [Params.periodicSusceptible, ← periodicSolution_const_mul,
      div_mul_cancel₀ _ hp.μ_pos.ne']
  have hSe : fixedPoint p.μ p.μ p.θ p.τ ≤ p.periodicSusceptible t :=
    fixedPoint_le_periodicSolution hp.μ_pos.le hp.μ_pos hp.τ_pos hp.θ_pos.le t
  have hSmax : p.periodicSusceptible t ≤ 1 := by
    refine (periodicSolution_le_periodicMax hp.μ_pos.le hp.μ_pos hp.τ_pos hp.θ_pos.le t).trans ?_
    rw [← div_self hp.μ_pos.ne']
    exact periodicMax_le hp.μ_pos.le hp.μ_pos hp.τ_pos hp.θ_pos.le
  have hcoef : 0 ≤ p.R₀ * q / p.μ := div_nonneg (mul_nonneg hp.R₀_pos.le hq) hp.μ_pos.le
  have hcoef' : p.R₀ * q / p.μ ≤ q := by
    exact (div_le_iff₀ hp.μ_pos).mpr (by
      rw [mul_comm q p.μ]
      exact mul_le_mul_of_nonneg_right hμ.le hq)
  rw [sub_div, div_self hp.μ_pos.ne', sub_mul, one_mul] at hUeq
  have hprod := mul_le_of_le_one_right hcoef hSmax
  linarith

-- When every delayed susceptible value is high, an exponential lower barrier
-- propagates from a strictly positive infected history.
private theorem infected_growth_bound (hp : p.Admissible) (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    {a b σ m l : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ) (hm : 0 < m) (hl : 0 ≤ l)
    (hgain : 1 + l ≤ (p.R₀ * exp (-p.μ * p.h) * σ) * exp (-l * p.h))
    (hSa : ∀ t ∈ Icc (a - p.h) b, σ ≤ S t) (hIa : ∀ t ∈ Icc (a - p.h) a, m < I t) :
    ∀ t ∈ Icc a b, m * exp (l * (t - a)) < I t := by
  let y := fun t => m * exp (l * (t - a))
  have hy : ∀ x, HasDerivAt y (l * y x) x := fun x =>
    ((((hasDerivAt_id' x).sub_const a).const_mul l).exp.const_mul m).congr_deriv (by
      dsimp [y]
      ring)
  intro t ht
  by_contra! hbad
  let K := Icc a t ∩ (fun x => I x - y x) ⁻¹' Iic 0
  have hIc := hsol.continuousOn_I.mono
    (show Icc a t ⊆ Ici (-p.h) from fun x hx => by
      have := hx.1
      simp only [mem_Ici]
      linarith [hp.h_pos])
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun x => (hy x).continuousAt
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    ((hIc.sub hyc.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  obtain ⟨v, hv, hvmin⟩ := hK.exists_isMinOn
    ⟨t, ⟨ht.1, le_rfl⟩, sub_nonpos.mpr hbad⟩ continuousOn_id
  have hva : v ∈ Icc a t := hv.1
  have hva' : a < v := by
    refine lt_of_le_of_ne hva.1 fun heq => ?_
    have hv' : I v ≤ y v := sub_nonpos.mp hv.2
    rw [← heq] at hv'
    exact (not_lt_of_ge (by simpa [y] using hv')) (hIa a ⟨by linarith [hp.h_pos], le_rfl⟩)
  have hai : y a - I a < 0 := by
    simpa [y] using sub_neg.mpr (hIa a ⟨by linarith [hp.h_pos], le_rfl⟩)
  have hcomp : (y v - I v) * exp (v - a) ≤ y a - I a := by
    refine infected_compare hp hsol (b := v) ha hy (fun x hx => ?_) v ⟨hva.1, le_rfl⟩
    have hxy : 0 ≤ m * exp (l * (x - a - p.h)) := mul_nonneg hm.le (exp_pos _).le
    have hIm : ∀ s ∈ Icc 0 p.h, m * exp (l * (x - a - p.h)) ≤ I (x - s) := by
      intro s hs
      by_cases hs' : x - s ≤ a
      · refine (mul_le_of_le_one_right hm.le (exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hl (by linarith [hs.2, hs'])))).trans ?_
        exact (hIa _ ⟨by linarith [hx.1, hs.2], hs'⟩).le
      · have hya : y (x - s) < I (x - s) := by
          by_contra! hf
          have hk : x - s ∈ K := ⟨⟨le_of_not_ge hs', by linarith [hs.1, hx.2, hva.2]⟩,
            sub_nonpos.mpr hf⟩
          exact (not_le_of_gt (show x - s < v by linarith [hx.2, hs.1])) (hvmin hk)
        exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hl)) hm.le).trans hya.le
    have hinc := incidence_ge_const hp hsol hS hI hσ hxy (ha.trans hx.1.le)
      (fun s hs => hSa _ ⟨by linarith [hs.2, hx.1],
        by linarith [hs.1, hx.2, hva.2, ht.2]⟩) hIm
    have heq : m * exp (l * (x - a - p.h)) = exp (-l * p.h) * y x := by
      rw [show l * (x - a - p.h) = -l * p.h + l * (x - a) by ring, exp_add]
      dsimp [y]
      ring
    rw [heq] at hinc
    calc
      l * y x + y x = (1 + l) * y x := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hgain
        (mul_nonneg hm.le (exp_pos _).le)).trans (by rw [mul_assoc]; exact hinc)
  have hv' : 0 ≤ y v - I v := sub_nonneg.mpr (sub_nonpos.mp hv.2)
  exact (not_lt_of_ge (mul_nonneg hv' (exp_pos _).le)) (hcomp.trans_lt hai)

/-- **Theorem 3 (permanence).** For admissible parameters (`μ, R₀, h, τ > 0`, `0 < θ < 1`, `f` a
delay kernel on `[0, h]`), if `R_* > 1` and `μ > R₀`, there is `c > 0` such that every solution with
`0 ≤ S, I ≤ 1` on `[-h, ∞)` and `I(0) > 0` eventually satisfies `S(t) ≥ c` and `I(t) ≥ c`, that is,
it eventually stays in `[c, 1] × [c, 1]`.

Source: S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with
pulse vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007
(2007), 64870, Section 3, Theorem 3 and Definition 3. -/
public theorem exists_eventually_le_susceptible_infected (p : Params) (hp : p.Admissible)
    (hR : 1 < p.persistenceNumber) (hμ : p.R₀ < p.μ) :
    ∃ c > 0, ∀ S I : ℝ → ℝ, p.IsSolution S I → (∀ t, -p.h ≤ t → S t ∈ Icc 0 1) →
      (∀ t, -p.h ≤ t → I t ∈ Icc 0 1) → 0 < I 0 → ∀ᶠ t in atTop, c ≤ S t ∧ c ≤ I t
    := by
  let F := fixedPoint p.μ p.μ p.θ p.τ
  let K := p.R₀ * exp (-p.μ * p.h)
  have hK : 0 < K := mul_pos hp.R₀_pos (exp_pos _)
  have hKF : 1 < K * F := by
    have heq : K * F = p.persistenceNumber := by
      dsimp [K, F]
      rw [← one_sub_mul_periodicMax, Params.persistenceNumber, Params.eradicationNumber,
        periodicMax, div_self hp.μ_pos.ne', one_mul]
      ring
    rwa [heq]
  have hF : 1 / K < F := by
    apply (div_lt_iff₀ hK).mpr
    rwa [mul_comm]
  have hF₁ : F ≤ 1 := by
    have h₁ := fixedPoint_le_periodicSolution hp.μ_pos.le hp.μ_pos hp.τ_pos hp.θ_pos.le 0
    have h₂ := periodicSolution_le_periodicMax hp.μ_pos.le hp.μ_pos hp.τ_pos hp.θ_pos.le 0
    have h₃ := periodicMax_le hp.μ_pos.le hp.μ_pos hp.τ_pos hp.θ_pos.le
    rw [div_self hp.μ_pos.ne'] at h₃
    exact h₁.trans (h₂.trans h₃)
  obtain ⟨σ, hσ₀, hσF⟩ := exists_between hF
  have hσ : 0 < σ := (div_pos one_pos hK).trans hσ₀
  let A := K * σ
  have hA : 1 < A := by
    simpa only [A, mul_comm K σ] using (div_lt_iff₀ hK).mp hσ₀
  let q := (F - σ) / 3
  have hq : 0 < q := by dsimp [q]; linarith
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith
  have hσq : σ ≤ F - 2 * q := by dsimp [q]; linarith
  have hlim : Tendsto (fun x : ℝ => exp (-p.μ * x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp.μ_pos))
  obtain ⟨d, hd⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hq))
  let D := max d 0
  have hD : 0 ≤ D := le_max_right _ _
  have hDq : exp (-p.μ * D) ≤ q := (hd _ (le_max_left _ _)).le
  let W := p.h + D + p.h
  have hW : p.h ≤ W := by dsimp [W]; linarith [hp.h_pos]
  let l := (A - 1) / (2 * (1 + A * p.h))
  have hA₀ : 0 < A := zero_lt_one.trans hA
  have den : 0 < 1 + A * p.h := by positivity [hp.h_pos]
  have hl : 0 < l := div_pos (sub_pos.mpr hA) (mul_pos two_pos den)
  have hgain : 1 + l ≤ A * exp (-l * p.h) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-l * p.h)) hA₀.le
    have heq : l * (1 + A * p.h) = (A - 1) / 2 := by
      dsimp [l]
      field_simp [den.ne']
    linarith [show l * (1 + A * p.h) = l + A * (l * p.h) by ring]
  let m := q * exp (-W) / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hmq : m < q := by
    have he := exp_le_one_iff.mpr (show -W ≤ 0 by linarith [hp.h_pos])
    dsimp [m]
    linarith [mul_le_of_le_one_right hq.le he]
  let B := fixedPoint (p.μ - p.R₀) p.μ p.θ p.τ / 2
  have hB : 0 < B := by
    have heq : fixedPoint (p.μ - p.R₀) p.μ p.θ p.τ = ((p.μ - p.R₀) / p.μ) * F := by
      dsimp [F]
      rw [fixedPoint, fixedPoint, div_self hp.μ_pos.ne', one_mul]
    dsimp [B]
    rw [heq]
    exact div_pos (mul_pos (div_pos (sub_pos.mpr hμ) hp.μ_pos) (hσ.trans hσF)) two_pos
  refine ⟨min B m, lt_min hB hm, ?_⟩
  intro S I hsol hS hI hI₀
  have hrecover {a b : ℝ} (ha : 0 ≤ a) (hIq : ∀ t ∈ Icc a b, I t ≤ q) :
      ∀ t ∈ Icc (a + W - p.h) b, σ ≤ S t := by
    intro t ht
    exact hσq.trans (susceptible_recovery hp hμ hsol hS hI hq.le hq₁ hD hDq ha hIq t
      ⟨by dsimp [W] at ht; linarith [ht.1], ht.2⟩)
  have hgrow {a b n : ℝ} (ha : 0 ≤ a) (hn : 0 < n) (hIq : ∀ t ∈ Icc a b, I t ≤ q)
      (hIn : ∀ t ∈ Icc (a + W - p.h) (a + W), n < I t) :
      ∀ t ∈ Icc (a + W) b, n * exp (l * (t - (a + W))) < I t :=
    infected_growth_bound hp hsol hS hI (by linarith [hp.h_pos]) hσ.le hn hl.le hgain
      (hrecover ha hIq) hIn
  have hdecay {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
      I a * exp (-(t - a)) ≤ I t := infected_decay_bound hp hsol hS hI ha hat
  -- A solution below the threshold forever would grow beyond the upper bound one.
  obtain ⟨u, hu, huq⟩ : ∃ u, 0 ≤ u ∧ q < I u := by
    by_contra! hsmall
    let n := I 0 * exp (-W) / 2
    have hn : 0 < n := by dsimp [n]; positivity
    have hhist : ∀ x ∈ Icc (0 + W - p.h) (0 + W), n < I x := by
      intro x hx
      have hx₀ : 0 ≤ x := by linarith [hx.1]
      have he := exp_le_exp.mpr (show -W ≤ -(x - 0) by linarith [hx.2])
      exact (show n < I 0 * exp (-W) by dsimp [n] at hn ⊢; linarith).trans_le
        ((mul_le_mul_of_nonneg_left he hI₀.le).trans (hdecay le_rfl hx₀))
    let v := 0 + W + 1 / (n * l)
    have hv : 0 + W ≤ v := le_add_of_nonneg_right (by positivity)
    have hv₀ : 0 ≤ v := by linarith [hp.h_pos]
    have hval := hgrow (a := 0) (b := v) le_rfl hn (fun x hx => hsmall x hx.1) hhist v
      ⟨hv, le_rfl⟩
    have he : n * (l * (v - (0 + W)) + 1) ≤ n * exp (l * (v - (0 + W))) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) hn.le
    have hv_eq : n * (l * (v - (0 + W)) + 1) = 1 + n := by
      dsimp [v]
      rw [add_sub_cancel_left]
      field_simp [hn.ne', hl.ne']
    have hb := (hI v (by linarith [hp.h_pos])).2
    linarith
  -- Start each excursion below the threshold at its last crossing of that level.
  have hpersist : ∀ t, u ≤ t → m ≤ I t := by
    intro t hut
    by_cases ht : q ≤ I t
    · exact hmq.le.trans ht
    · have htq := lt_of_not_ge ht
      have hc {a : ℝ} (ha : 0 ≤ a) : ContinuousOn I (Icc a t) :=
        hsol.continuousOn_I.mono (fun x hx => by
          have := hx.1
          simp only [mem_Ici]
          linarith [hp.h_pos])
      let C := Icc u t ∩ I ⁻¹' {q}
      have hC : IsCompact C := isCompact_Icc.of_isClosed_subset
        ((hc hu).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
      obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc' hut (hc hu) ⟨htq.le, huq.le⟩
      obtain ⟨a, haC, haMax⟩ := hC.exists_isMaxOn ⟨x, hx, hxeq⟩ continuousOn_id
      have hau : u ≤ a := haC.1.1
      have hat : a ≤ t := haC.1.2
      have haq : I a = q := haC.2
      have ha : 0 ≤ a := hu.trans hau
      have hlow : ∀ x ∈ Icc a t, I x ≤ q := by
        intro y hy
        by_contra! hyq
        obtain ⟨z, hz, hzeq⟩ := intermediate_value_Icc' hy.2 (hc (ha.trans hy.1))
          ⟨htq.le, hyq.le⟩
        have hza : a ≤ z := hy.1.trans hz.1
        have hza' : z ≤ a := haMax ⟨⟨hau.trans hza, hz.2⟩, hzeq⟩
        have : y = a := le_antisymm (hz.1.trans hza') hy.1
        exact hyq.ne' (this ▸ haq)
      have hshort : ∀ x ∈ Icc a (a + W), m < I x := by
        intro x hx
        have he := exp_le_exp.mpr (show -W ≤ -(x - a) by linarith [hx.2])
        have hb := hdecay ha hx.1
        rw [haq] at hb
        exact (show m < q * exp (-W) by dsimp [m] at hm ⊢; linarith).trans_le
          ((mul_le_mul_of_nonneg_left he hq.le).trans hb)
      rcases le_total t (a + W) with h | h
      · exact (hshort t ⟨hat, h⟩).le
      · have hg := hgrow ha hm hlow
          (fun x hx => hshort x ⟨by linarith [hx.1], hx.2⟩) t ⟨h, le_rfl⟩
        have he : 1 ≤ exp (l * (t - (a + W))) :=
          one_le_exp_iff.mpr (mul_nonneg hl.le (sub_nonneg.mpr h))
        exact (le_mul_of_one_le_right hm.le he).trans hg.le
  have hSus := (p.eventually_fixedPoint_sub_le hp hsol hS hI hμ (ε := B) hB).2
  filter_upwards [hSus, eventually_ge_atTop u] with t hSt ht
  refine ⟨(min_le_left _ _).trans ?_, (min_le_right _ _).trans (hpersist t ht)⟩
  dsimp [B] at *
  linarith

end WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted
