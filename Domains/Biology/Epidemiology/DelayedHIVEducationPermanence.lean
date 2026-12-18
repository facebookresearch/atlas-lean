/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.DelayedHIVEducation
public import Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permanence of the infection in the delayed HIV/AIDS model

For the delayed HIV/AIDS model with education campaigns of Denu, Ngoma and Salako (2021), with
admissible parameters, `β₁, β₂ ≤ β₀` and `β₀ > 𝒟₀`, the infected class is uniformly permanent
for the solutions starting in the phase set `𝒳_u` with a positive infected history, and
`limsup I ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ))`.

The proof is direct. While `I` stays below a level `ℓ` under that bound, the campaign
information `Z` and then the general susceptibles `S₀` relax, after a time that does not depend
on the solution, to a regime where `β₀ S₀ ≥ μ + d + κ` with `κ > 0`. There
`I' ≥ (μ + d + κ) I(t - u) - (μ + d) I`, so the minimum of `I` over a delay window cannot
decrease, and with an exponential weight `I` grows without bound. This gives the bound on the
limit superior; combined with the decay bound `I' ≥ -(μ + d) I` on each excursion of `I`
below `ℓ`, it gives one eventual lower bound for all such solutions.

## Main results

* `permanence` (Theorem 1.6 and Lemma 5.1): there is `m > 0` with eventually `I(t) ≥ m` for
  every such solution, and frequently `I(t) ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ)) - δ` for
  every `δ > 0`.

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021); published in Computational and Applied
  Mathematics 40(6) (2021), article 210, doi:10.1007/s40314-021-01601-8. Statement numbers here
  are those of the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted

open Filter Set Domains.Biology.Epidemiology.DelayedHIVEducation
open Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet
open scoped Topology

/-- Closed-form comparison bound for `f' ≤ A - k f` on an interval. -/
private theorem le_of_deriv_le {f f' : ℝ → ℝ} {a b A k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hle : ∀ x ∈ Ico a b, f' x ≤ A - k * f x) {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ A / k + (f a - A / k) * Real.exp (-(k * (x - a))) := by
  have hg := le_gronwallBound_of_liminf_deriv_right_le (δ := f a) (K := -k) (ε := A) hf
    (fun s hs _ hr => (hd s hs).liminf_right_slope_le hr) le_rfl
    (fun s hs => by linarith [hle s hs]) x hx
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hk.ne')] at hg
  have key : f a * Real.exp (-k * (x - a)) + A / -k * (Real.exp (-k * (x - a)) - 1) =
      A / k + (f a - A / k) * Real.exp (-(k * (x - a))) := by
    rw [neg_mul, div_neg]; ring
  linarith

/-- Closed-form comparison bound for `f' ≥ A - k f` on an interval. -/
private theorem ge_of_deriv_ge {f f' : ℝ → ℝ} {a b A k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hge : ∀ x ∈ Ico a b, A - k * f x ≤ f' x) {x : ℝ} (hx : x ∈ Icc a b) :
    A / k + (f a - A / k) * Real.exp (-(k * (x - a))) ≤ f x := by
  have h := le_of_deriv_le (f := fun s => -f s) (f' := fun s => -f' s) (A := -A) hk hf.neg
    (fun s hs => (hd s hs).neg) (fun s hs => by linarith [hge s hs]) hx
  have e : -A / k = -(A / k) := neg_div k A
  rw [e] at h
  linarith

/-- The minimum over a delay window cannot decrease under `f' ≥ a f(t - u) - b f` with
`0 ≤ b < a` and a positive minimum. -/
private theorem le_of_delay_ge {f f' : ℝ → ℝ} {a b u t₀ T m : ℝ} (hf : Continuous f)
    (hd : ∀ t ∈ Ico t₀ T, HasDerivWithinAt f (f' t) (Ici t) t)
    (hge : ∀ t ∈ Ico t₀ T, a * f (t - u) - b * f t ≤ f' t) (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hab : b < a) (hm : 0 < m) (hinit : ∀ t ∈ Icc (t₀ - u) t₀, m ≤ f t) :
    ∀ t ∈ Icc t₀ T, m ≤ f t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁, hfx₁⟩ := hcon
  set A : Set ℝ := {x | x ∈ Icc t₀ T ∧ f x < m} with hA
  have hAne : A.Nonempty := ⟨x₁, hx₁, hfx₁⟩
  have hAbdd : BddBelow A := ⟨t₀, fun x hx => hx.1.1⟩
  set xs := sInf A with hxs
  have hxs₀ : t₀ ≤ xs := le_csInf hAne (fun x hx => hx.1.1)
  have hxs₁ : xs ≤ x₁ := csInf_le hAbdd ⟨hx₁, hfx₁⟩
  have hbefore : ∀ y ∈ Ico t₀ xs, m ≤ f y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have : xs ≤ y := csInf_le hAbdd ⟨⟨hy.1, by linarith [hy.2, hx₁.2]⟩, hlt⟩
    linarith [hy.2]
  have hxsm : m ≤ f xs := by
    rcases eq_or_lt_of_le hxs₀ with h | h
    · exact hinit xs ⟨by linarith, h.symm.le⟩
    · have ht : Tendsto f (𝓝[<] xs) (𝓝 (f xs)) :=
        hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT h] with y hy
      exact hbefore y ⟨hy.1.le, hy.2⟩
  have hwin : ∀ y ∈ Icc (t₀ - u) xs, m ≤ f y := by
    intro y hy
    rcases lt_or_ge y t₀ with h | h
    · exact hinit y ⟨hy.1, h.le⟩
    · rcases lt_or_eq_of_le hy.2 with h' | h'
      · exact hbefore y ⟨h, h'⟩
      · rw [h']; exact hxsm
  have hxsT : xs < T := by
    have hne : xs ≠ x₁ := by
      rintro rfl
      linarith
    exact lt_of_lt_of_le (lt_of_le_of_ne hxs₁ hne) hx₁.2
  have hev : ∀ᶠ z in 𝓝[>] xs, m ≤ f z := by
    rcases eq_or_lt_of_le hxsm with h | h
    · have hpos : 0 < f' xs := by
        have h1 := hge xs ⟨hxs₀, hxsT⟩
        have h2 := hwin (xs - u) ⟨by linarith, by linarith⟩
        have h3 := mul_le_mul_of_nonneg_left h2 ha
        rw [← h] at h1
        nlinarith
      have ht := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl xs)).mp
        (hd xs ⟨hxs₀, hxsT⟩).Ioi_of_Ici
      filter_upwards [ht.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with z hz hz'
      rw [slope_def_field] at hz
      have hzx : 0 < z - xs := sub_pos.mpr hz'
      have : 0 < f z - f xs := by
        by_contra hneg
        push Not at hneg
        have : (f z - f xs) / (z - xs) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hzx.le
        linarith
      linarith
    · have ht : Tendsto f (𝓝[>] xs) (𝓝 (f xs)) :=
        hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [ht.eventually (lt_mem_nhds h)] with z hz using hz.le
  obtain ⟨e, he, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨z, hzA, hz⟩ := exists_lt_of_csInf_lt hAne (show sInf A < e from he)
  have hz₀ : xs ≤ z := csInf_le hAbdd hzA
  have hzne : z ≠ xs := by
    rintro rfl
    linarith [hzA.2]
  have : m ≤ f z := hsub ⟨lt_of_le_of_ne hz₀ (Ne.symm hzne), hz⟩
  linarith [hzA.2]

/-- Lower bound on the right derivative of the infected class. -/
private theorem rhsI_ge (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (hIu : ∀ s, -p.u ≤ s → 0 ≤ I s) {s X : ℝ} (hs : 0 ≤ s) (hX : X ≤ p.β₀ * S₀ s) :
    X * I (s - p.u) - (p.μ + p.d) * I s ≤
      p.β₀ * S₀ s * I (s - p.u) + p.β₁ * S₁ s * I (s - p.u) + p.β₂ * S₂ s * I (s - p.u) -
        p.μ * I s - p.d * I s := by
  have hIsu := hIu (s - p.u) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hX hIsu
  have hb₁ := hp.β₁_pos
  have hb₂ := hp.β₂_pos
  have hS₁ := (hnn s hs).2.1
  have hS₂ := (hnn s hs).2.2.1
  have h2 : 0 ≤ p.β₁ * S₁ s * I (s - p.u) := by positivity
  have h3 : 0 ≤ p.β₂ * S₂ s * I (s - p.u) := by positivity
  linarith

/-- The infected class decays at most at rate `μ + d`. -/
private theorem I_ge_exp (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (hIu : ∀ s, -p.u ≤ s → 0 ≤ I s) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    I a * Real.exp (-((p.μ + p.d) * (t - a))) ≤ I t := by
  have hk : 0 < p.μ + p.d := by linarith [hp.μ_pos, hp.d_pos]
  have h := ge_of_deriv_ge (A := 0) hk hx.continuous_I.continuousOn
    (fun s hs => hx.hasDerivWithinAt_I s (ha.trans hs.1))
    (fun s hs => by
      have := rhsI_ge p hp hnn hIu (X := 0) (ha.trans hs.1)
        (mul_nonneg hp.β₀_pos.le (hnn s (ha.trans hs.1)).1)
      linarith) ⟨hat, le_rfl⟩
  simpa using h

/-- The threshold level in terms of the force of infection: below it, the equilibrium value
of `β₀ S₀` exceeds `μ + d`. -/
private theorem lt_of_lt_level (p : Params) (hp : p.Admissible) {ℓ : ℝ}
    (hℓ : ℓ < p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ))) :
    (p.μ + p.d) * (p.μ + p.β₀ * ℓ + p.γ * (p.q * ℓ / p.η)) < p.β₀ * p.B := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hη := hp.η_pos
  have hq := hp.q_pos; have hb₀ := hp.β₀_pos
  have hγ : 0 < p.γ := by
    have := hp.γ₀_pos; have := hp.γ₁_pos; have := hp.γ₂_pos; unfold Params.γ; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = p.D₀ := ⟨_, rfl⟩
  rw [← hD] at hℓ
  have hDB : D * p.B = (p.μ + p.d) * p.μ := by
    rw [hD]; unfold Params.D₀; field_simp
  have hD0 : 0 < D := by rw [hD]; unfold Params.D₀; positivity
  have hden : 0 < D * (p.β₀ + p.q / p.η * p.γ) := by positivity
  rw [lt_div_iff₀ hden] at hℓ
  have h1 := mul_lt_mul_of_pos_right hℓ hB
  have e1 : ℓ * (D * (p.β₀ + p.q / p.η * p.γ)) * p.B =
      p.μ * ((p.μ + p.d) * (p.β₀ * ℓ + p.γ * (p.q * ℓ / p.η))) := by
    rw [show ℓ * (D * (p.β₀ + p.q / p.η * p.γ)) * p.B =
      (D * p.B) * (ℓ * (p.β₀ + p.q / p.η * p.γ)) by ring, hDB]
    field_simp
  have e2 : p.μ * (p.β₀ - D) * p.B = p.μ * (p.β₀ * p.B - (p.μ + p.d) * p.μ) := by
    rw [← hDB]; ring
  rw [e1, e2] at h1
  have h3 := lt_of_mul_lt_mul_left h1 hμ.le
  linarith

/-- Choice of the constants in `key`. -/
private theorem exists_consts (p : Params) (hp : p.Admissible) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ < p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ))) :
    ∃ K ε κ ρ : ℝ, 0 < K ∧ 0 < ε ∧ 0 < κ ∧ 0 < ρ ∧
      K = p.μ + p.β₀ * ℓ + p.γ * (p.q * ℓ / p.η + ε) ∧
      p.μ + p.d + κ ≤ p.β₀ * (p.B / K - p.B / K * ρ) := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hη := hp.η_pos
  have hq := hp.q_pos; have hb₀ := hp.β₀_pos
  have hγ : 0 < p.γ := by
    have := hp.γ₀_pos; have := hp.γ₁_pos; have := hp.γ₂_pos; unfold Params.γ; positivity
  have hc : 0 < p.μ + p.d := by linarith
  have hcK₀ := lt_of_lt_level p hp hℓ
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = p.μ + p.β₀ * ℓ + p.γ * (p.q * ℓ / p.η) := ⟨_, rfl⟩
  rw [← hK₀] at hcK₀
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  obtain ⟨c, hc'⟩ : ∃ c, c = p.μ + p.d := ⟨_, rfl⟩
  rw [← hc'] at hcK₀ hc ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = (K₀ + p.β₀ * p.B / c) / 2 := ⟨_, rfl⟩
  have hβB : K₀ < p.β₀ * p.B / c := by rw [lt_div_iff₀ hc]; linarith
  have hK₀K : K₀ < K := by rw [hK]; linarith
  have hK0 : 0 < K := by linarith
  have hcK : c < p.β₀ * p.B / K := by
    rw [lt_div_iff₀ hK0]
    have : c * K = (c * K₀ + p.β₀ * p.B) / 2 := by
      rw [hK]; field_simp
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (p.β₀ * p.B / K - c) / 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  refine ⟨K, (K - K₀) / p.γ, κ, κ * K / (p.β₀ * p.B), hK0, div_pos (by linarith) hγ, hκ0,
    by positivity, ?_, ?_⟩
  · have : p.γ * ((K - K₀) / p.γ) = K - K₀ := by field_simp
    rw [mul_add, this, hK₀]; ring
  · have h3 : p.β₀ * (p.B / K - p.B / K * (κ * K / (p.β₀ * p.B))) = p.β₀ * p.B / K - κ := by
      field_simp
    rw [h3]
    have h4 : p.β₀ * p.B / K = c + 2 * κ := by rw [hκ]; ring
    linarith

/-- While `I ≤ ℓ` on `[t₁, t₂]`, the campaign information relaxes towards `q ℓ / η`. -/
private theorem Z_le (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I) {ℓ t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁) (hℓ0 : 0 ≤ ℓ)
    (hZ0 : Z t₁ ≤ p.q * p.B / (p.μ * p.η)) (hI : ∀ s ∈ Icc t₁ t₂, I s ≤ ℓ)
    (hs : s ∈ Icc t₁ t₂) :
    Z s ≤ p.q * ℓ / p.η + p.q * p.B / (p.μ * p.η) * Real.exp (-(p.η * (s - t₁))) := by
  have hη := hp.η_pos; have hq := hp.q_pos; have hB := hp.B_pos; have hμ := hp.μ_pos
  have h := le_of_deriv_le (A := p.q * ℓ) hη hx.continuous_Z.continuousOn
    (fun x hx' => hx.hasDerivWithinAt_Z x (ht₁.trans hx'.1))
    (fun x hx' => by
      have := mul_le_mul_of_nonneg_left (hI x ⟨hx'.1, hx'.2.le⟩) hq.le
      linarith) hs
  have hZ1 : Z t₁ - p.q * ℓ / p.η ≤ p.q * p.B / (p.μ * p.η) := by
    have : 0 ≤ p.q * ℓ / p.η := by positivity
    linarith
  have h2 := mul_le_mul_of_nonneg_right hZ1 (Real.exp_pos (-(p.η * (s - t₁)))).le
  linarith

/-- While `I ≤ ℓ` with `ℓ` below the threshold level, after a uniform time the force of
infection on `S₀` exceeds the removal rate `μ + d` by a uniform margin. -/
private theorem key (p : Params) (hp : p.Admissible) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ < p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ))) :
    ∃ T ≥ p.u, ∃ κ > 0, ∀ S₀ S₁ S₂ Z I : ℝ → ℝ, p.IsSolution S₀ S₁ S₂ Z I →
      (∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t) →
      (∀ t, 0 ≤ t → Z t ≤ p.q * p.B / (p.μ * p.η)) →
      ∀ t₁ t₂, 0 ≤ t₁ → (∀ s ∈ Icc t₁ t₂, I s ≤ ℓ) →
        ∀ t ∈ Icc (t₁ + T) t₂, p.μ + p.d + κ ≤ p.β₀ * S₀ t := by
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hη := hp.η_pos
  have hq := hp.q_pos; have hb₀ := hp.β₀_pos
  have hγ : 0 < p.γ := by
    have := hp.γ₀_pos; have := hp.γ₁_pos; have := hp.γ₂_pos; unfold Params.γ; positivity
  obtain ⟨K, ε, κ, ρ, hK, hε, hκ, hρ, hKeq, hbound⟩ := exists_consts p hp hℓ0 hℓ
  obtain ⟨Zb, hZb_def⟩ : ∃ Zb, Zb = p.q * p.B / (p.μ * p.η) := ⟨_, rfl⟩
  have hZb : 0 ≤ Zb := by rw [hZb_def]; positivity
  -- the time for `Z` to relax
  have hZt : Tendsto (fun T => Zb * Real.exp (-(p.η * T))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun T => p.η * T) atTop atTop :=
      tendsto_id.const_mul_atTop hη
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul Zb
  obtain ⟨TZ, hTZε, hTZu⟩ :=
    ((hZt.eventually (ge_mem_nhds hε)).and (eventually_ge_atTop p.u)).exists
  -- the time for `S₀` to relax
  have hSt : Tendsto (fun T => Real.exp (-(K * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hK)
  obtain ⟨TS, hTSρ, hTS0⟩ :=
    ((hSt.eventually (ge_mem_nhds hρ)).and (eventually_ge_atTop 0)).exists
  refine ⟨TZ + TS, by linarith, κ, hκ, ?_⟩
  intro S₀ S₁ S₂ Z I hx hnn hZbd t₁ t₂ ht₁ hI t ht
  have hTZ0 : 0 ≤ TZ := le_trans hp.u_nonneg hTZu
  -- the campaign information
  have hZ : ∀ s ∈ Icc (t₁ + TZ) t₂, Z s ≤ p.q * ℓ / p.η + ε := by
    intro s hs
    have h := Z_le p hp hx ht₁ hℓ0 (hZbd t₁ ht₁) hI (s := s) ⟨by linarith [hs.1], hs.2⟩
    rw [← hZb_def] at h
    have hE : Real.exp (-(p.η * (s - t₁))) ≤ Real.exp (-(p.η * TZ)) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    have h3 := mul_le_mul_of_nonneg_left hE hZb
    have h4 : Zb * Real.exp (-(p.η * TZ)) ≤ ε := hTZε
    linarith
  -- the general susceptibles
  have hS := ge_of_deriv_ge (A := p.B) (k := K) (a := t₁ + TZ) (b := t₂) hK
    hx.continuous_S₀.continuousOn
    (fun x hx' => hx.hasDerivWithinAt_S₀ x (by linarith [hx'.1]))
    (fun x hx' => by
      have hx0 : 0 ≤ x := by linarith [hx'.1]
      have hS0 := (hnn x hx0).1
      have hZx := hZ x ⟨hx'.1, hx'.2.le⟩
      have hIx := hI (x - p.u) ⟨by linarith [hx'.1], by linarith [hx'.2, hp.u_nonneg]⟩
      have e1 : p.γ * S₀ x * Z x ≤ p.γ * S₀ x * (p.q * ℓ / p.η + ε) :=
        mul_le_mul_of_nonneg_left hZx (by positivity)
      have e2 : p.β₀ * S₀ x * I (x - p.u) ≤ p.β₀ * S₀ x * ℓ :=
        mul_le_mul_of_nonneg_left hIx (by positivity)
      have e3 : K * S₀ x = p.μ * S₀ x + p.β₀ * S₀ x * ℓ +
          p.γ * S₀ x * (p.q * ℓ / p.η + ε) := by
        rw [hKeq]; ring
      linarith) (x := t) ⟨by linarith [ht.1], ht.2⟩
  have hSa := (hnn (t₁ + TZ) (by linarith)).1
  have hE : Real.exp (-(K * (t - (t₁ + TZ)))) ≤ ρ := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hTSρ
    nlinarith [ht.1]
  have hBK : 0 < p.B / K := by positivity
  have h1 : p.B / K - p.B / K * ρ ≤ S₀ t := by
    have := mul_le_mul_of_nonneg_left hE hBK.le
    have h0 : -(p.B / K) * Real.exp (-(K * (t - (t₁ + TZ)))) ≤
        (S₀ (t₁ + TZ) - p.B / K) * Real.exp (-(K * (t - (t₁ + TZ)))) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hb₀.le
  linarith

/-- Weak persistence: the infected class frequently comes close to the threshold level. -/
private theorem frequently_ge (p : Params) (hp : p.Admissible)
    {S₀ S₁ S₂ Z I : ℝ → ℝ} (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (hIu : ∀ s, -p.u ≤ s → 0 ≤ I s) (hZbd : ∀ t, 0 ≤ t → Z t ≤ p.q * p.B / (p.μ * p.η))
    (hIpos : ∀ s, -p.u ≤ s → 0 < I s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ t in atTop,
      p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ)) - δ ≤ I t := by
  set L := p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ)) with hL_def
  set ℓ := L - δ with hℓ_def
  have hu := hp.u_nonneg
  have hc : 0 < p.μ + p.d := by linarith [hp.μ_pos, hp.d_pos]
  by_contra hcon
  rw [not_frequently] at hcon
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hcon
  set T₁ := max T₀ 0 with hT₁_def
  have hT₁ : ∀ t, T₁ ≤ t → I t < ℓ := fun t ht =>
    lt_of_not_ge (hT₀ t ((le_max_left _ _).trans ht))
  have hT₁0 : 0 ≤ T₁ := le_max_right _ _
  have hℓ0 : 0 < ℓ := by
    have := hT₁ T₁ le_rfl
    have := (hnn T₁ (le_max_right _ _)).2.2.2.2
    linarith
  obtain ⟨T, hTu, κ, hκ, hkey⟩ := key p hp hℓ0.le (by linarith)
  set t₃ := T₁ + T with ht₃_def
  have hS : ∀ t, t₃ ≤ t → p.μ + p.d + κ ≤ p.β₀ * S₀ t := fun t ht =>
    hkey S₀ S₁ S₂ Z I hx hnn hZbd T₁ t (le_max_right _ _)
      (fun s hs => (hT₁ s hs.1).le) t ⟨ht, le_rfl⟩
  set lam := κ / (2 * (1 + p.u * (p.μ + p.d + κ))) with hlam_def
  have hden : 0 < 2 * (1 + p.u * (p.μ + p.d + κ)) := by positivity
  have hlam : 0 < lam := div_pos hκ hden
  have hlameq : lam * (2 * (1 + p.u * (p.μ + p.d + κ))) = κ := by
    simp only [hlam_def]; field_simp
  set a := (p.μ + p.d + κ) * Real.exp (-(lam * p.u)) with ha_def
  have ha : 0 ≤ a := by positivity
  have hab : p.μ + p.d + lam < a := by
    have h1 := Real.add_one_le_exp (-(lam * p.u))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ p.μ + p.d + κ)
    nlinarith
  set J := fun t => I t * Real.exp (-(lam * (t - t₃))) with hJ_def
  have hJc : Continuous J :=
    hx.continuous_I.mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).neg))
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨t₃, by linarith, le_rfl⟩ : (Icc (t₃ - p.u) t₃).Nonempty) hJc.continuousOn
  have hm₀ : 0 < J x₀ :=
    mul_pos (hIpos x₀ (by linarith [hx₀.1, hT₁0])) (Real.exp_pos _)
  set t := t₃ + ℓ / (J x₀ * lam) with ht_def
  have htt : t₃ ≤ t := by
    have : 0 ≤ ℓ / (J x₀ * lam) := by positivity
    linarith
  have hJt := le_of_delay_ge (f := J)
    (f' := fun s => (p.β₀ * S₀ s * I (s - p.u) + p.β₁ * S₁ s * I (s - p.u) +
      p.β₂ * S₂ s * I (s - p.u) - p.μ * I s - p.d * I s - lam * I s) *
        Real.exp (-(lam * (s - t₃))))
    (a := a) (b := p.μ + p.d + lam) (u := p.u) (t₀ := t₃) (T := t) (m := J x₀) hJc
    (fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1, hT₁0]
      have hE : HasDerivAt (fun y => Real.exp (-(lam * (y - t₃))))
          (Real.exp (-(lam * (s - t₃))) * -(lam * 1)) s :=
        (((hasDerivAt_id s).sub_const t₃).const_mul lam).neg.exp
      exact ((hx.hasDerivWithinAt_I s hs0).mul hE.hasDerivWithinAt).congr_deriv (by ring))
    (fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1, hT₁0]
      have hEE : Real.exp (-(lam * p.u)) * Real.exp (-(lam * (s - p.u - t₃))) =
          Real.exp (-(lam * (s - t₃))) := by
        rw [← Real.exp_add]; congr 1; ring
      have hr := rhsI_ge p hp hnn hIu hs0 (hS s hs.1)
      have hE0 := Real.exp_pos (-(lam * (s - t₃)))
      have e : a * J (s - p.u) - (p.μ + p.d + lam) * J s =
          ((p.μ + p.d + κ) * I (s - p.u) - (p.μ + p.d + lam) * I s) *
            Real.exp (-(lam * (s - t₃))) := by
        simp only [hJ_def, ha_def]
        rw [← hEE]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hE0.le)
    hu ha hab hm₀ (fun s hs => hmin hs) t ⟨htt, le_rfl⟩
  have hIt := hT₁ t (by linarith)
  have h1 := Real.add_one_le_exp (lam * (t - t₃))
  have hEE : Real.exp (-(lam * (t - t₃))) * Real.exp (lam * (t - t₃)) = 1 := by
    rw [← Real.exp_add]; simp
  have hX : lam * (t - t₃) = ℓ / J x₀ := by
    simp only [ht_def]; field_simp; ring
  have hIeq : I t = J t * Real.exp (lam * (t - t₃)) := by
    simp only [hJ_def]; rw [mul_assoc, hEE, mul_one]
  have h2 : J x₀ * (ℓ / J x₀ + 1) ≤ I t := by
    rw [hIeq, ← hX]
    exact mul_le_mul hJt h1 (by positivity) (le_trans hm₀.le hJt)
  have h3 : J x₀ * (ℓ / J x₀ + 1) = ℓ + J x₀ := by field_simp
  linarith

/-- On every excursion after a time where `I ≥ ℓ`, the infected class stays above
`ℓ e^{-(μ + d) T}`. -/
private theorem excursion (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ S₀ t ∧ 0 ≤ S₁ t ∧ 0 ≤ S₂ t ∧ 0 ≤ Z t ∧ 0 ≤ I t)
    (hIu : ∀ s, -p.u ≤ s → 0 ≤ I s) {ℓ T κ : ℝ} (hℓ : 0 < ℓ) (hTu : p.u ≤ T) (hκ : 0 < κ)
    (hkey : ∀ t₁ t₂, 0 ≤ t₁ → (∀ s ∈ Icc t₁ t₂, I s ≤ ℓ) →
      ∀ t ∈ Icc (t₁ + T) t₂, p.μ + p.d + κ ≤ p.β₀ * S₀ t)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (hIt₀ : ℓ ≤ I t₀) (ht : t₀ ≤ t) :
    ℓ * Real.exp (-((p.μ + p.d) * T)) ≤ I t := by
  have hc : 0 < p.μ + p.d := by linarith [hp.μ_pos, hp.d_pos]
  have hu := hp.u_nonneg
  set m := ℓ * Real.exp (-((p.μ + p.d) * T)) with hm_def
  have hm : 0 < m := by positivity
  have hmℓ : m ≤ ℓ := by
    have : Real.exp (-((p.μ + p.d) * T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  set A : Set ℝ := Icc t₀ t ∩ {s | ℓ ≤ I s} with hA_def
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hx.continuous_I)
  have hAne : A.Nonempty := ⟨t₀, ⟨le_rfl, ht⟩, hIt₀⟩
  have hAbdd : BddAbove A := ⟨t, fun s hs => hs.1.2⟩
  set t₁ := sSup A with ht₁_def
  have ht₁A : t₁ ∈ A := hAc.csSup_mem hAne hAbdd
  have hafter : ∀ s ∈ Ioc t₁ t, I s < ℓ := by
    intro s hs
    by_contra hle
    push Not at hle
    have : s ≤ t₁ := le_csSup hAbdd ⟨⟨by linarith [ht₁A.1.1, hs.1], hs.2⟩, hle⟩
    linarith [hs.1]
  have ht₁0 : 0 ≤ t₁ := le_trans ht₀ ht₁A.1.1
  rcases eq_or_lt_of_le ht₁A.1.2 with h | h
  · rw [← h]
    exact hmℓ.trans ht₁A.2
  · have hIt₁ : I t₁ ≤ ℓ := by
      have htd : Tendsto I (𝓝[>] t₁) (𝓝 (I t₁)) :=
        hx.continuous_I.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htd ?_
      filter_upwards [Ioo_mem_nhdsGT h] with s hs
      exact (hafter s ⟨hs.1, hs.2.le⟩).le
    have hle : ∀ s ∈ Icc t₁ t, I s ≤ ℓ := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h' | h'
      · rw [← h']; exact hIt₁
      · exact (hafter s ⟨h', hs.2⟩).le
    have hms : ∀ s ∈ Icc t₁ (t₁ + T), m ≤ I s := by
      intro s hs
      have h1 := I_ge_exp p hp hx hnn hIu ht₁0 hs.1
      have h2 : Real.exp (-((p.μ + p.d) * T)) ≤ Real.exp (-((p.μ + p.d) * (s - t₁))) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2])
      have h4 : ℓ * Real.exp (-((p.μ + p.d) * (s - t₁))) ≤
          I t₁ * Real.exp (-((p.μ + p.d) * (s - t₁))) :=
        mul_le_mul_of_nonneg_right ht₁A.2 (Real.exp_pos _).le
      have h5 := mul_le_mul_of_nonneg_left h2 hℓ.le
      linarith
    rcases le_or_gt t (t₁ + T) with h' | h'
    · exact hms t ⟨h.le, h'⟩
    · refine le_of_delay_ge (f := I)
        (f' := fun s => p.β₀ * S₀ s * I (s - p.u) + p.β₁ * S₁ s * I (s - p.u) +
          p.β₂ * S₂ s * I (s - p.u) - p.μ * I s - p.d * I s)
        (a := p.μ + p.d + κ) (b := p.μ + p.d) (u := p.u) (t₀ := t₁ + T) (T := t) (m := m)
        hx.continuous_I
        (fun s hs => hx.hasDerivWithinAt_I s (by linarith [hs.1]))
        (fun s hs => rhsI_ge p hp hnn hIu (by linarith [hs.1])
          (hkey t₁ t ht₁0 hle s ⟨hs.1, hs.2.le⟩))
        hu (by linarith) (by linarith) hm
        (fun s hs => hms s ⟨by linarith [hs.1], hs.2⟩) t ⟨h'.le, le_rfl⟩

/-- **Permanence of the infection in the delayed HIV/AIDS model.** Let the parameters `p` be
admissible (`Params.Admissible`) with `β₁ ≤ β₀`, `β₂ ≤ β₀` and `β₀ > 𝒟₀` (`Params.D₀`). Then there
is `m > 0` such that every solution `(S₀, S₁, S₂, Z, I)` (`Params.IsSolution`) whose initial state
with history `I` lies in the phase set `𝒳_u` (`Params.InPhaseSet`), with `S₀(0) > 0` and
`I > 0` on `[-u, 0]`, satisfies:

1. eventually `I(t) ≥ m`, so `liminf I ≥ m`, with `m` the same for all such solutions;
2. for every `δ > 0`, frequently as `t → ∞`,
   `I(t) ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ)) - δ`, that is,
   `limsup I ≥ μ (β₀ - 𝒟₀) / (𝒟₀ (β₀ + (q / η) γ))`, with `γ = γ₀ + γ₁ + γ₂` (`Params.γ`).

The matching upper bound `limsup I ≤ (μ + d) (β₀ - 𝒟₀) / (𝒟₀ β₀)` for nonnegative solutions is
`Params.IsSolution.eventually_I_le_of_D₀_lt`.

Source: D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
education campaigns", arXiv:2101.05925v2 (2021), Section 1.2, Theorem 1.6, (1.19) and (1.20), and
Section 5, Lemma 5.1, (5.1). -/
public theorem permanence (p : Params) (hp : p.Admissible) (hβ₁ : p.β₁ ≤ p.β₀)
    (hβ₂ : p.β₂ ≤ p.β₀) (h : p.D₀ < p.β₀) :
    ∃ m > 0, ∀ S₀ S₁ S₂ Z I : ℝ → ℝ, p.IsSolution S₀ S₁ S₂ Z I →
      p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I → 0 < S₀ 0 → (∀ θ ∈ Icc (-p.u) 0, 0 < I θ) →
        (∀ᶠ t in atTop, m ≤ I t) ∧
          ∀ δ > 0, ∃ᶠ t in atTop,
            p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ)) - δ ≤ I t
    := by
  -- the lower bounds do not need `β₁, β₂ ≤ β₀`, which enter only the matching upper bound
  have _ := hβ₁
  have _ := hβ₂
  have hB := hp.B_pos; have hμ := hp.μ_pos; have hd := hp.d_pos; have hη := hp.η_pos
  have hq := hp.q_pos; have hb₀ := hp.β₀_pos
  have hγ : 0 < p.γ := by
    have := hp.γ₀_pos; have := hp.γ₁_pos; have := hp.γ₂_pos; unfold Params.γ; positivity
  have hD : 0 < p.D₀ := by unfold Params.D₀; positivity
  set L := p.μ * (p.β₀ - p.D₀) / (p.D₀ * (p.β₀ + p.q / p.η * p.γ)) with hL_def
  have hL : 0 < L := by
    have : 0 < p.β₀ - p.D₀ := by linarith
    positivity
  obtain ⟨T, hTu, κ, hκ, hkey⟩ := key p hp (half_pos hL).le (half_lt_self hL)
  refine ⟨L / 2 * Real.exp (-((p.μ + p.d) * T)), by positivity, ?_⟩
  intro S₀ S₁ S₂ Z I hx h0 _ hI
  have hnn := nonneg_of_inPhaseSet p hp hx h0
  have hIu : ∀ s, -p.u ≤ s → 0 ≤ I s := by
    intro s hs
    rcases le_total 0 s with h' | h'
    · exact (hnn s h').2.2.2.2
    · exact h0.2.2.2.2.1 s ⟨hs, h'⟩
  have hZbd : ∀ t, 0 ≤ t → Z t ≤ p.q * p.B / (p.μ * p.η) := fun t ht =>
    (hx.inPhaseSet hp hnn h0 ht).2.2.2.2.2.2
  have hIpos : ∀ s, -p.u ≤ s → 0 < I s := by
    intro s hs
    rcases le_total 0 s with h' | h'
    · have h1 := I_ge_exp p hp hx hnn hIu le_rfl h'
      have h2 : 0 < I 0 := hI 0 ⟨by linarith [hp.u_nonneg], le_rfl⟩
      have h3 : 0 < I 0 * Real.exp (-((p.μ + p.d) * (s - 0))) := by positivity
      linarith
    · exact hI s ⟨hs, h'⟩
  have hfreq := fun δ (hδ : 0 < δ) => frequently_ge p hp hx hnn hIu hZbd hIpos hδ
  refine ⟨?_, fun δ hδ => hfreq δ hδ⟩
  obtain ⟨t₀, ht₀ℓ, ht₀⟩ := ((hfreq (L / 2) (half_pos hL)).and_eventually
    (eventually_ge_atTop 0)).exists
  refine eventually_atTop.2 ⟨t₀, fun t ht => ?_⟩
  exact excursion p hp hx hnn hIu (half_pos hL) hTu hκ
    (hkey S₀ S₁ S₂ Z I hx hnn hZbd) ht₀ (by linarith) ht

end WantedExt.Biology.Epidemiology.DelayedHIVEducationWanted
