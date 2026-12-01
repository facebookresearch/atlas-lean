/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.PoissonRateMLE
public import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-!
# Vaccine efficacy as one minus the incidence rate ratio

A randomized trial has a vaccine arm and a control arm. Each arm accumulates a total surveillance
time, the person-time at risk, `Tv > 0` in the vaccine arm and `Tp > 0` in the control arm, and the
numbers of confirmed cases `Xv` and `Xp` are independent Poisson counts with means `rv * Tv` and
`rp * Tp`, where `rv ≥ 0` and `rp > 0` are the incidence rates per unit of person-time. The vaccine
efficacy is `vaccineEfficacy rv rp = 1 - rv / rp`, one minus the incidence rate ratio `rv / rp`.
This is the estimand of F. P. Polack, S. J. Thomas, N. Kitchin et al., *Safety and Efficacy of the
BNT162b2 mRNA Covid-19 Vaccine*, N. Engl. J. Med. 383 (2020), 2603–2615
(doi:10.1056/NEJMoa2034577), "Statistical Analysis", which estimates it by `100 × (1 - IRR)` with
the rates in cases per 1000 person-years.

The likelihood of the rates `(rv, rp)` at the observed counts is
`poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp`, the probability of the observed counts
(`pi_poissonMeasure_real_singleton_pair`). It is the product of the Poisson kernels
`e^{-rv Tv} (rv Tv)^Xv` and `e^{-rp Tp} (rp Tp)^Xp` times the constant `1 / (Xv! Xp!)`, so it has
the maximizers of that product.

## Main results

* `image_vaccineEfficacy`: on the parameter space `rv ≥ 0`, `rp > 0`, the vaccine efficacy takes
  exactly the values in `(-∞, 1]`. It is `0` exactly when `rv = rp`
  (`vaccineEfficacy_eq_zero_iff`) and `1` exactly when `rv = 0` (`vaccineEfficacy_eq_one_iff`).
* `sep_isMaxOn_likelihood`: for `Xp > 0`, the only maximizer of the likelihood on the parameter
  space is `(Xv / Tv, Xp / Tp)`.
* `bijOn_reparam`: `(e, rp) ↦ ((1 - e) * rp, rp)` maps the pairs with `e ≤ 1`, `rp > 0` bijectively
  onto the parameter space; its inverse is `(rv, rp) ↦ (vaccineEfficacy rv rp, rp)`.
* `sep_isMaxOn_likelihood_vaccineEfficacy`: for `Xp > 0`, the only maximizer of the likelihood
  written in the parametrization `(e, rp)`, with `rv = (1 - e) * rp`, is
  `(1 - (Xv / Tv) / (Xp / Tp), Xp / Tp)`.
* `vaccineEfficacy_estimate_eq_one_iff`: for `Xp > 0`, the estimate `1 - (Xv / Tv) / (Xp / Tp)` is
  `1` exactly when `Xv = 0`; it is at most `1` (`vaccineEfficacy_estimate_le_one`).
* `exists_isMaxOn_likelihood_Ioi_iff`: on the restricted parameter space `rv > 0`, `rp > 0`, where
  the vaccine efficacy takes exactly the values in `(-∞, 1)` (`image_vaccineEfficacy_Ioi`), the
  likelihood has a maximizer if and only if `Xv > 0` and `Xp > 0`.
* `isLUB_likelihood_Ioi_of_eq_zero`: for `Xv = 0`, the supremum of the likelihood over the
  restricted parameter space is its value at `(0, Xp / Tp)`; it is the limit as
  `(rv, rp) → (0, Xp / Tp)` within the restricted space and is attained at no point of it. For
  `Xp > 0` it is also the limit as `rv → 0` with `rp = Xp / Tp`
  (`tendsto_likelihood_of_eq_zero`).
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace Domains.Biology.Epidemiology.VaccineEfficacy

/-- **Vaccine efficacy.** In a two-arm trial with incidence rate `rv ≥ 0` in the vaccine arm and
`rp > 0` in the control arm, in cases per unit of person-time at risk, the vaccine efficacy is
`1 - rv / rp`, one minus the incidence rate ratio `rv / rp`: the proportional reduction in
incidence attributable to vaccination. It is `0` when `rv = rp` (no effect) and `1` when `rv = 0`
(complete protection). For `rp = 0` the formula gives `1`, as `rv / 0 = 0`. Polack et al.,
N. Engl. J. Med. 383 (2020), "Statistical Analysis", estimate it by `100 × (1 - IRR)`. -/
noncomputable def vaccineEfficacy (rv rp : ℝ) : ℝ :=
  1 - rv / rp

/-- A strict inequality against `f a` at every other point of `s` makes `a` the only maximizer
of `f` on `s`. -/
private theorem isMaxOn_iff_eq_of_forall_lt {α : Type*} {f : α → ℝ} {s : Set α} {a x : α}
    (ha : a ∈ s) (hlt : ∀ y ∈ s, y ≠ a → f y < f a) (hx : x ∈ s) :
    IsMaxOn f s x ↔ x = a := by
  rw [isMaxOn_iff]
  constructor
  · intro h
    by_contra hne
    exact (hlt x hx hne).not_ge (h a ha)
  · rintro rfl y hy
    rcases eq_or_ne y x with rfl | hne
    · exact le_rfl
    · exact (hlt y hy hne).le

/-- A strict inequality against `f a` at every other point of `s ∋ a` makes `{a}` the set of
maximizers of `f` on `s`. -/
private theorem sep_isMaxOn_eq_singleton {α : Type*} {f : α → ℝ} {s : Set α} {a : α}
    (ha : a ∈ s) (hlt : ∀ y ∈ s, y ≠ a → f y < f a) : {x ∈ s | IsMaxOn f s x} = {a} := by
  ext x
  simp only [mem_sep_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact (isMaxOn_iff_eq_of_forall_lt ha hlt hx).mp h
  · rintro rfl
    exact ⟨ha, (isMaxOn_iff_eq_of_forall_lt ha hlt ha).mpr rfl⟩

@[simp]
theorem vaccineEfficacy_zero_left (rp : ℝ) : vaccineEfficacy 0 rp = 1 := by
  simp [vaccineEfficacy]

theorem vaccineEfficacy_le_one {rv rp : ℝ} (hrv : 0 ≤ rv) (hrp : 0 ≤ rp) :
    vaccineEfficacy rv rp ≤ 1 := by
  unfold vaccineEfficacy
  linarith [div_nonneg hrv hrp]

theorem vaccineEfficacy_lt_one_iff {rv rp : ℝ} (hrp : 0 < rp) :
    vaccineEfficacy rv rp < 1 ↔ 0 < rv := by
  unfold vaccineEfficacy
  rw [sub_lt_self_iff, div_pos_iff_of_pos_right hrp]

theorem vaccineEfficacy_eq_one_iff {rv rp : ℝ} (hrp : rp ≠ 0) :
    vaccineEfficacy rv rp = 1 ↔ rv = 0 := by
  unfold vaccineEfficacy
  rw [sub_eq_self, div_eq_zero_iff]
  simp [hrp]

theorem vaccineEfficacy_eq_zero_iff {rv rp : ℝ} (hrp : rp ≠ 0) :
    vaccineEfficacy rv rp = 0 ↔ rv = rp := by
  unfold vaccineEfficacy
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hrp]

theorem one_sub_vaccineEfficacy_mul {rv rp : ℝ} (hrp : rp ≠ 0) :
    (1 - vaccineEfficacy rv rp) * rp = rv := by
  unfold vaccineEfficacy
  rw [sub_sub_cancel, div_mul_cancel₀ rv hrp]

theorem vaccineEfficacy_one_sub_mul {e rp : ℝ} (hrp : rp ≠ 0) :
    vaccineEfficacy ((1 - e) * rp) rp = e := by
  unfold vaccineEfficacy
  rw [mul_div_assoc, div_self hrp, mul_one, sub_sub_cancel]

/-- **Range of the vaccine efficacy.** On the parameter space of a vaccine-arm rate `rv ≥ 0` and a
control-arm rate `rp > 0`, the vaccine efficacy `1 - rv / rp` takes exactly the values in
`(-∞, 1]`. -/
theorem image_vaccineEfficacy :
    (fun θ : ℝ × ℝ => vaccineEfficacy θ.1 θ.2) '' (Ici 0 ×ˢ Ioi 0) = Iic 1 := by
  ext e
  constructor
  · rintro ⟨⟨rv, rp⟩, ⟨hrv, hrp⟩, rfl⟩
    exact vaccineEfficacy_le_one hrv (le_of_lt hrp)
  · intro he
    exact ⟨(1 - e, 1), ⟨sub_nonneg.mpr he, one_pos⟩, by simp [vaccineEfficacy]⟩

theorem image_vaccineEfficacy_Ioi :
    (fun θ : ℝ × ℝ => vaccineEfficacy θ.1 θ.2) '' (Ioi 0 ×ˢ Ioi 0) = Iio 1 := by
  ext e
  constructor
  · rintro ⟨⟨rv, rp⟩, ⟨hrv, hrp⟩, rfl⟩
    exact (vaccineEfficacy_lt_one_iff hrp).mpr hrv
  · intro he
    exact ⟨(1 - e, 1), ⟨sub_pos.mpr he, one_pos⟩, by simp [vaccineEfficacy]⟩

/-- **The vaccine efficacy and the control-arm rate parametrize the model.** The map
`(e, rp) ↦ ((1 - e) * rp, rp)` is a bijection from the pairs with `e ≤ 1` and `rp > 0` onto the
parameter space of rates `rv ≥ 0`, `rp > 0`. Its inverse is
`(rv, rp) ↦ (vaccineEfficacy rv rp, rp)`, by `vaccineEfficacy_one_sub_mul` and
`one_sub_vaccineEfficacy_mul`. -/
theorem bijOn_reparam :
    BijOn (fun ψ : ℝ × ℝ => ((1 - ψ.1) * ψ.2, ψ.2)) (Iic 1 ×ˢ Ioi 0) (Ici 0 ×ˢ Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e, rp⟩ ⟨he, hrp⟩
    exact ⟨mul_nonneg (sub_nonneg.mpr he) (le_of_lt hrp), hrp⟩
  · rintro ⟨e, rp⟩ ⟨-, hrp⟩ ⟨e', rp'⟩ ⟨-, -⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have : 1 - e = 1 - e' := mul_right_cancel₀ (ne_of_gt hrp) h1
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rintro ⟨rv, rp⟩ ⟨hrv, hrp⟩
    exact ⟨(vaccineEfficacy rv rp, rp), ⟨vaccineEfficacy_le_one hrv (le_of_lt hrp), hrp⟩,
      by simp [one_sub_vaccineEfficacy_mul (ne_of_gt hrp)]⟩

theorem bijOn_reparam_Ioi :
    BijOn (fun ψ : ℝ × ℝ => ((1 - ψ.1) * ψ.2, ψ.2)) (Iio 1 ×ˢ Ioi 0) (Ioi 0 ×ˢ Ioi 0) := by
  refine ⟨?_, (bijOn_reparam.injOn).mono (prod_mono Iio_subset_Iic_self subset_rfl), ?_⟩
  · rintro ⟨e, rp⟩ ⟨he, hrp⟩
    exact ⟨mul_pos (sub_pos.mpr he) hrp, hrp⟩
  · rintro ⟨rv, rp⟩ ⟨hrv, hrp⟩
    exact ⟨(vaccineEfficacy rv rp, rp), ⟨(vaccineEfficacy_lt_one_iff hrp).mpr hrv, hrp⟩,
      by simp [one_sub_vaccineEfficacy_mul (ne_of_gt hrp)]⟩

theorem likelihood_lt {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv Xp : ℕ) {rv rp : ℝ}
    (hrv : 0 ≤ rv) (hrp : 0 ≤ rp) (hne : (rv, rp) ≠ (Xv / Tv, Xp / Tp)) :
    poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp <
      poissonLik (Xv / Tv * Tv) Xv * poissonLik (Xp / Tp * Tp) Xp := by
  have ha0 := poissonLik_nonneg (mul_nonneg hrv hTv.le) Xv
  have hb0 := poissonLik_nonneg (mul_nonneg hrp hTp.le) Xp
  have hA : 0 < poissonLik (Xv / Tv * Tv) Xv := by
    rw [div_mul_cancel₀ _ hTv.ne']
    exact poissonLik_natCast_self_pos Xv
  have hB : 0 < poissonLik (Xp / Tp * Tp) Xp := by
    rw [div_mul_cancel₀ _ hTp.ne']
    exact poissonLik_natCast_self_pos Xp
  by_cases h1 : rv = Xv / Tv
  · have h2 : rp ≠ Xp / Tp := fun h2 => hne (by rw [h1, h2])
    calc _ ≤ poissonLik (Xv / Tv * Tv) Xv * poissonLik (rp * Tp) Xp :=
          mul_le_mul_of_nonneg_right (poissonLik_mul_le hTv Xv hrv) hb0
      _ < _ := mul_lt_mul_of_pos_left (poissonLik_mul_lt hTp Xp hrp h2) hA
  · calc _ ≤ poissonLik (rv * Tv) Xv * poissonLik (Xp / Tp * Tp) Xp :=
          mul_le_mul_of_nonneg_left (poissonLik_mul_le hTp Xp hrp) ha0
      _ < _ := mul_lt_mul_of_pos_right (poissonLik_mul_lt hTv Xv hrv h1) hB

theorem likelihood_le {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv Xp : ℕ) {rv rp : ℝ}
    (hrv : 0 ≤ rv) (hrp : 0 ≤ rp) :
    poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp ≤
      poissonLik (Xv / Tv * Tv) Xv * poissonLik (Xp / Tp * Tp) Xp := by
  by_cases h : (rv, rp) = (Xv / Tv, Xp / Tp)
  · simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  · exact (likelihood_lt hTv hTp Xv Xp hrv hrp h).le

/-- **Maximum likelihood estimates of the two rates.** Let `Tv, Tp > 0` be the person-time at risk
in the vaccine and control arms and `Xv`, `Xp > 0` the numbers of cases, independent Poisson counts
with means `rv * Tv` and `rp * Tp`, so that the likelihood of the rates is
`poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp`. On the parameter space `rv ≥ 0`, `rp > 0`, the
set of maximizers of the likelihood is `{(Xv / Tv, Xp / Tp)}`: the likelihood has a maximum at
`(Xv / Tv, Xp / Tp)` and at no other point. -/
theorem sep_isMaxOn_likelihood {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv : ℕ) {Xp : ℕ}
    (hXp : 0 < Xp) :
    {θ ∈ Ici (0 : ℝ) ×ˢ Ioi (0 : ℝ) |
        IsMaxOn (fun θ : ℝ × ℝ => poissonLik (θ.1 * Tv) Xv * poissonLik (θ.2 * Tp) Xp)
          (Ici 0 ×ˢ Ioi 0) θ} = {((Xv : ℝ) / Tv, (Xp : ℝ) / Tp)} := by
  refine sep_isMaxOn_eq_singleton
    ⟨div_nonneg Xv.cast_nonneg hTv.le, div_pos (Nat.cast_pos.mpr hXp) hTp⟩ ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩ hne
  exact likelihood_lt hTv hTp Xv Xp ha (le_of_lt hb) hne

/-- A parameter `rv ≥ 0`, `rp > 0` maximizes the likelihood on the parameter space if and only if
it is `(Xv / Tv, Xp / Tp)` (`sep_isMaxOn_likelihood`). -/
theorem isMaxOn_likelihood_iff {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv : ℕ) {Xp : ℕ}
    (hXp : 0 < Xp) {rv rp : ℝ} (hrv : 0 ≤ rv) (hrp : 0 < rp) :
    IsMaxOn (fun θ : ℝ × ℝ => poissonLik (θ.1 * Tv) Xv * poissonLik (θ.2 * Tp) Xp)
        (Ici 0 ×ˢ Ioi 0) (rv, rp) ↔ rv = Xv / Tv ∧ rp = Xp / Tp := by
  have h := Set.ext_iff.mp (sep_isMaxOn_likelihood hTv hTp Xv hXp) (rv, rp)
  simp only [mem_sep_iff, mem_singleton_iff, Prod.mk.injEq] at h
  rw [← h]
  exact ⟨fun hmax => ⟨⟨hrv, hrp⟩, hmax⟩, fun h' => h'.2⟩

/-- **Maximum likelihood estimate of the vaccine efficacy.** Let `Tv, Tp > 0` be the person-time at
risk in the vaccine and control arms and `Xv`, `Xp > 0` the numbers of cases, independent Poisson
counts with means `rv * Tv` and `rp * Tp`. Write the likelihood
`poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp` in the parametrization `(e, rp)` by the vaccine
efficacy `e ≤ 1` and the control-arm rate `rp > 0`, with `rv = (1 - e) * rp` (`bijOn_reparam`). Its
set of maximizers is `{(vaccineEfficacy (Xv / Tv) (Xp / Tp), Xp / Tp)}`: it has a maximum at
`e = 1 - (Xv / Tv) / (Xp / Tp)` and `rp = Xp / Tp`, and at no other point. -/
theorem sep_isMaxOn_likelihood_vaccineEfficacy {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv : ℕ)
    {Xp : ℕ} (hXp : 0 < Xp) :
    {ψ ∈ Iic (1 : ℝ) ×ˢ Ioi (0 : ℝ) |
        IsMaxOn (fun ψ : ℝ × ℝ => poissonLik ((1 - ψ.1) * ψ.2 * Tv) Xv * poissonLik (ψ.2 * Tp) Xp)
          (Iic 1 ×ˢ Ioi 0) ψ} = {(vaccineEfficacy (Xv / Tv) (Xp / Tp), (Xp : ℝ) / Tp)} := by
  have hp : 0 < (Xp : ℝ) / Tp := div_pos (Nat.cast_pos.mpr hXp) hTp
  refine sep_isMaxOn_eq_singleton
    ⟨vaccineEfficacy_le_one (div_nonneg Xv.cast_nonneg hTv.le) hp.le, hp⟩ ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩ hne
  dsimp only
  rw [one_sub_vaccineEfficacy_mul hp.ne']
  refine likelihood_lt hTv hTp Xv Xp (mul_nonneg (sub_nonneg.mpr ha) (le_of_lt hb)) (le_of_lt hb)
    fun h => hne ?_
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h1, rfl⟩ := h
  refine ⟨?_, rfl⟩
  calc a = vaccineEfficacy ((1 - a) * (Xp / Tp)) (Xp / Tp) :=
        (vaccineEfficacy_one_sub_mul hp.ne').symm
    _ = vaccineEfficacy (Xv / Tv) (Xp / Tp) := by rw [h1]

/-- A pair with `e ≤ 1` and `rp > 0` maximizes the likelihood in the parametrization `(e, rp)` if
and only if it is `(vaccineEfficacy (Xv / Tv) (Xp / Tp), Xp / Tp)`
(`sep_isMaxOn_likelihood_vaccineEfficacy`). -/
theorem isMaxOn_likelihood_vaccineEfficacy_iff {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv : ℕ)
    {Xp : ℕ} (hXp : 0 < Xp) {e rp : ℝ} (he : e ≤ 1) (hrp : 0 < rp) :
    IsMaxOn (fun ψ : ℝ × ℝ => poissonLik ((1 - ψ.1) * ψ.2 * Tv) Xv * poissonLik (ψ.2 * Tp) Xp)
        (Iic 1 ×ˢ Ioi 0) (e, rp) ↔ e = vaccineEfficacy (Xv / Tv) (Xp / Tp) ∧ rp = Xp / Tp := by
  have h := Set.ext_iff.mp (sep_isMaxOn_likelihood_vaccineEfficacy hTv hTp Xv hXp) (e, rp)
  simp only [mem_sep_iff, mem_singleton_iff, Prod.mk.injEq] at h
  rw [← h]
  exact ⟨fun hmax => ⟨⟨he, hrp⟩, hmax⟩, fun h' => h'.2⟩

theorem vaccineEfficacy_estimate_le_one {Tv Tp : ℝ} (hTv : 0 ≤ Tv) (hTp : 0 ≤ Tp) (Xv Xp : ℕ) :
    vaccineEfficacy (Xv / Tv) (Xp / Tp) ≤ 1 :=
  vaccineEfficacy_le_one (div_nonneg Xv.cast_nonneg hTv) (div_nonneg Xp.cast_nonneg hTp)

/-- **The boundary estimate of the vaccine efficacy.** For person-times `Tv, Tp > 0` and case
counts `Xv` and `Xp > 0`, the estimate `vaccineEfficacy (Xv / Tv) (Xp / Tp)`, which is
`1 - (Xv / Tv) / (Xp / Tp)`, equals `1` if and only if `Xv = 0`. -/
theorem vaccineEfficacy_estimate_eq_one_iff {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv : ℕ)
    {Xp : ℕ} (hXp : 0 < Xp) : vaccineEfficacy (Xv / Tv) (Xp / Tp) = 1 ↔ Xv = 0 := by
  rw [vaccineEfficacy_eq_one_iff (div_pos (Nat.cast_pos.mpr hXp) hTp).ne', div_eq_zero_iff]
  simp [hTv.ne']

/-- **No maximum likelihood estimate on the restricted parameter space without cases in both
arms.** Let `Tv, Tp > 0` be the person-time at risk in the vaccine and control arms and `Xv`, `Xp`
the numbers of cases, independent Poisson counts with means `rv * Tv` and `rp * Tp`. On the
restricted parameter space `rv > 0`, `rp > 0`, where the vaccine efficacy takes exactly the values
in `(-∞, 1)` (`image_vaccineEfficacy_Ioi`), the likelihood
`poissonLik (rv * Tv) Xv * poissonLik (rp * Tp) Xp` has a maximizer if and only if `Xv > 0` and
`Xp > 0`. -/
theorem exists_isMaxOn_likelihood_Ioi_iff {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xv Xp : ℕ) :
    (∃ θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        IsMaxOn (fun θ : ℝ × ℝ => poissonLik (θ.1 * Tv) Xv * poissonLik (θ.2 * Tp) Xp)
          (Ioi 0 ×ˢ Ioi 0) θ) ↔ 0 < Xv ∧ 0 < Xp := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hmax⟩
    have hfa : 0 < poissonLik (a * Tv) Xv := poissonLik_pos (mul_pos ha hTv) Xv
    have hgb : 0 < poissonLik (b * Tp) Xp := poissonLik_pos (mul_pos hb hTp) Xp
    rw [isMaxOn_iff] at hmax
    constructor
    · refine (exists_isMaxOn_poissonLik_mul_Ioi_iff hTv Xv).mp
        ⟨a, ha, isMaxOn_iff.mpr fun x hx => ?_⟩
      exact le_of_mul_le_mul_right (hmax (x, b) ⟨hx, hb⟩) hgb
    · refine (exists_isMaxOn_poissonLik_mul_Ioi_iff hTp Xp).mp
        ⟨b, hb, isMaxOn_iff.mpr fun y hy => ?_⟩
      exact le_of_mul_le_mul_left (hmax (a, y) ⟨ha, hy⟩) hfa
  · rintro ⟨hXv, hXp⟩
    refine ⟨(Xv / Tv, Xp / Tp),
      ⟨div_pos (Nat.cast_pos.mpr hXv) hTv, div_pos (Nat.cast_pos.mpr hXp) hTp⟩, ?_⟩
    rw [isMaxOn_iff]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact likelihood_le hTv hTp Xv Xp (le_of_lt ha) (le_of_lt hb)

/-- **Without cases in the vaccine arm the supremum on the restricted parameter space is not
attained.** Let `Tv, Tp > 0` be the person-time at risk in the vaccine and control arms, with no
case in the vaccine arm and `Xp` cases in the control arm, independent Poisson counts with means
`rv * Tv` and `rp * Tp`. On the restricted parameter space `rv > 0`, `rp > 0`, the likelihood
`poissonLik (rv * Tv) 0 * poissonLik (rp * Tp) Xp` has as least upper bound its value at the
boundary point `(0, Xp / Tp)`, which is the limit of the likelihood as `(rv, rp) → (0, Xp / Tp)`
within the restricted space, and the likelihood is below that value at every point of the
restricted space. -/
theorem isLUB_likelihood_Ioi_of_eq_zero {Tv Tp : ℝ} (hTv : 0 < Tv) (hTp : 0 < Tp) (Xp : ℕ) :
    IsLUB ((fun θ : ℝ × ℝ => poissonLik (θ.1 * Tv) 0 * poissonLik (θ.2 * Tp) Xp) ''
        (Ioi 0 ×ˢ Ioi 0)) (poissonLik (0 * Tv) 0 * poissonLik (Xp / Tp * Tp) Xp) ∧
      Tendsto (fun θ : ℝ × ℝ => poissonLik (θ.1 * Tv) 0 * poissonLik (θ.2 * Tp) Xp)
        (𝓝[Ioi 0 ×ˢ Ioi 0] (0, Xp / Tp))
        (𝓝 (poissonLik (0 * Tv) 0 * poissonLik (Xp / Tp * Tp) Xp)) ∧
      ∀ θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        poissonLik (θ.1 * Tv) 0 * poissonLik (θ.2 * Tp) Xp <
          poissonLik (0 * Tv) 0 * poissonLik (Xp / Tp * Tp) Xp := by
  set L : ℝ × ℝ → ℝ := fun θ => poissonLik (θ.1 * Tv) 0 * poissonLik (θ.2 * Tp) Xp with hL
  have hcont : Continuous L := by
    simp only [hL]
    exact ((continuous_poissonLik 0).comp (continuous_fst.mul continuous_const)).mul
      ((continuous_poissonLik Xp).comp (continuous_snd.mul continuous_const))
  have hlt : ∀ θ ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), L θ < L (0, Xp / Tp) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have := likelihood_lt hTv hTp 0 Xp (le_of_lt ha) (le_of_lt hb)
      (fun h => (ne_of_gt ha) (by simpa using congrArg Prod.fst h))
    simpa [hL] using this
  have htends : Tendsto L (𝓝[Ioi 0 ×ˢ Ioi 0] (0, Xp / Tp)) (𝓝 (L (0, Xp / Tp))) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmem : ((0 : ℝ), (Xp : ℝ) / Tp) ∈ closure (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    rw [closure_prod_eq, closure_Ioi]
    exact ⟨le_rfl, div_nonneg Xp.cast_nonneg hTp.le⟩
  have : (𝓝[Ioi 0 ×ˢ Ioi 0] ((0 : ℝ), (Xp : ℝ) / Tp)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hmem
  refine ⟨isLUB_of_mem_closure ?_ ?_, htends, hlt⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    exact (hlt θ hθ).le
  · exact mem_closure_of_tendsto htends
      (eventually_mem_nhdsWithin.mono fun θ hθ => mem_image_of_mem L hθ)

/-- With no case in the vaccine arm, the likelihood at `(rv, Xp / Tp)` tends to its value at
`(0, Xp / Tp)` as `rv` decreases to `0`. For `Tv, Tp > 0` that value is the least upper bound of
the likelihood on the restricted parameter space `rv > 0`, `rp > 0`
(`isLUB_likelihood_Ioi_of_eq_zero`), and for `Xp > 0` and `Tp > 0` the points `(rv, Xp / Tp)` with
`rv > 0` lie in that space. -/
theorem tendsto_likelihood_of_eq_zero {Tv Tp : ℝ} (Xp : ℕ) :
    Tendsto (fun rv : ℝ => poissonLik (rv * Tv) 0 * poissonLik (Xp / Tp * Tp) Xp) (𝓝[>] 0)
      (𝓝 (poissonLik (0 * Tv) 0 * poissonLik (Xp / Tp * Tp) Xp)) := by
  have hcont : Continuous fun rv : ℝ => poissonLik (rv * Tv) 0 * poissonLik (Xp / Tp * Tp) Xp :=
    ((continuous_poissonLik 0).comp (continuous_id.mul continuous_const)).mul continuous_const
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Domains.Biology.Epidemiology.VaccineEfficacy
