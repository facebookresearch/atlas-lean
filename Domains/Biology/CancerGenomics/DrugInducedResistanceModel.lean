/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.InducedDrugResistance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sensitive-cell exposure and identification under constant doses

We use the sensitive-resistant tumour model of Greene, Gevertz and Sontag (2019), with
carrying capacity and sensitive growth rate both scaled to one. `fieldS` and `fieldR` are its
right-hand sides; `IsSolution` is their integral formulation for measurable dosing.
The public import supplies global existence, uniqueness on nonnegative time and invariance
(`exists_unique_solution`), the tumour-free equilibrium (`isSolution_zero`), convergence to
`(0, 1)` from every nonzero physical state (`tendsto_resistant`), and identifiability from
the eight volume observations in Eq. (A13) (`identifiable`).

Two consequences are useful without choosing a particular solution. First, every increase in
the resistant fraction accounts for at least the spontaneous conversion accumulated on that
interval. Second, suppose treatment starts with `R(0) = 0` and `0 < S(0) < 1`. If resistant cells
grow more slowly than sensitive cells and treatment is cytotoxic, six constant-dose observations
identify the initial sensitive fraction and all four parameters without either third derivative
or the ramp dose.

Reference: J. M. Greene, J. L. Gevertz and E. D. Sontag, “Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment”, JCO Clinical
Cancer Informatics 3 (2019), 1–20, Appendix, Theorems 1–2 and Eqs. (A13)–(A17).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.DrugInducedResistanceModel

open Domains.Biology.CancerGenomics.InducedDrugResistance Filter MeasureTheory Set Topology

/-- At any real dose $v$ and state $(S, R)$, adding the sensitive and resistant rates cancels
both conversion terms, leaving $(1 - S - R)(S + p_r R) - d v S$. No sign condition is needed.
Source: derived here by adding Eqs. (A1) and (A2) of Greene, Gevertz and Sontag (2019). -/
theorem volume_rate (p : Params) (v S R : ℝ) :
    fieldS p v S R + fieldR p v S R = (1 - (S + R)) * (S + p.pr * R) - p.d * v * S := by
  unfold fieldS fieldR
  ring

/-- For any real parameters and resistant fraction, if $S > 0$, the resistant growth rates
at two distinct doses agree exactly when $\alpha = 0$ (pure selection).
Source: derived here from the induction term in Greene, Gevertz and Sontag (2019), Eq. (A2). -/
theorem resistant_rates_eq_iff_no_induction (p : Params) {v w S : ℝ} (R : ℝ)
    (hvw : v ≠ w) (hS : 0 < S) : fieldR p v S R = fieldR p w S R ↔ p.α = 0 := by
  have h : fieldR p v S R - fieldR p w S R = p.α * ((v - w) * S) := by
    unfold fieldR
    ring
  rw [← sub_eq_zero, h, mul_eq_zero]
  exact or_iff_left (mul_ne_zero (sub_ne_zero.mpr hvw) hS.ne')

private theorem fieldR_intervalIntegrable {p : Params} {u S R : ℝ → ℝ} {M s₀ r₀ t : ℝ}
    (hu : IsDose M u) (hx : IsSolution p u s₀ r₀ S R) (ht : 0 ≤ t) :
    IntervalIntegrable (fun z => fieldR p (u z) (S z) (R z)) volume 0 t := by
  have hsub : uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
  have hS := hx.1.mono hsub
  have hR := hx.2.1.mono hsub
  have hU : IntervalIntegrable u volume 0 t := by
    rw [intervalIntegrable_iff, uIoc_of_le ht]
    apply Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hu.1.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hu.2 z hz.1.le).1]
    exact (hu.2 z hz.1.le).2
  have hg : ContinuousOn (fun z => p.pr * (1 - (S z + R z)) * R z) (uIcc 0 t) := by fun_prop
  exact hg.intervalIntegrable.add
    ((intervalIntegrable_const.add (hU.const_mul p.α)).mul_continuousOn hS)

/-- For a solution with $\varepsilon > 0$, $\alpha, d \ge 0$, $p_r > 0$, a measurable dose
bounded between zero and $M$ on nonnegative time, and an initial state in the physical
triangle, the increase $R(b) - R(a)$ dominates $\varepsilon$ times the integral of the
sensitive fraction on every $0 \le a \le b$.
Source: derived here on arbitrary intervals from the resistant-cell equation in Greene,
Gevertz and Sontag (2019), Eq. (A2), and the invariant triangle of Appendix Theorem 1. -/
theorem sensitiveExposure_le_resistantGain {p : Params} (hp : p.Admissible)
    {M s₀ r₀ : ℝ} {u S R : ℝ → ℝ} (hu : IsDose M u) (h₀ : (s₀, r₀) ∈ triangle)
    (hx : IsSolution p u s₀ r₀ S R) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    p.ε * (∫ z in a..b, S z) ≤ R b - R a := by
  have hb := ha.trans hab
  have hmem := (exists_unique_solution hp hu h₀).2.2 S R hx
  have hi := fun t (ht : 0 ≤ t) => fieldR_intervalIntegrable hu hx (t := t) ht
  have hSi : IntervalIntegrable S volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hx.1.mono (show Icc a b ⊆ Ici 0 from fun _ hz => ha.trans hz.1))
  have hRi := (hi a ha).symm.trans (hi b hb)
  calc
    p.ε * (∫ z in a..b, S z) = ∫ z in a..b, p.ε * S z :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ z in a..b, fieldR p (u z) (S z) (R z) := by
      apply intervalIntegral.integral_mono_on hab (hSi.const_mul _) hRi
      intro z hz
      obtain ⟨hs, hr, hv⟩ := hmem z (ha.trans hz.1)
      have hg := mul_nonneg (mul_nonneg hp.2.2.2.le (sub_nonneg.mpr hv)) hr
      have hc := mul_nonneg (mul_nonneg hp.2.1 (hu.2 z (ha.trans hz.1)).1) hs
      unfold fieldR
      linarith only [hg, hc]
    _ = R b - R a := by
      rw [(hx.2.2 b hb).2, (hx.2.2 a ha).2, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hi b hb) (hi a ha)]

/-- In a sensitive-resistant tumour solution with $\varepsilon > 0$, $\alpha, d \ge 0$,
$p_r > 0$, measurable dose in $[0, M]$ for nonnegative time, and initial state in the
physical triangle, the resistant fraction is nondecreasing on $[0, \infty)$.
Source: Greene, Gevertz and Sontag (2019), Appendix, proof of Theorem 2. -/
theorem resistant_monotoneOn {p : Params} (hp : p.Admissible) {M s₀ r₀ : ℝ} {u S R : ℝ → ℝ}
    (hu : IsDose M u) (h₀ : (s₀, r₀) ∈ triangle) (hx : IsSolution p u s₀ r₀ S R) :
    MonotoneOn R (Ici 0) := by
  intro a ha b _ hab
  have hmem := (exists_unique_solution hp hu h₀).2.2 S R hx
  have hi : 0 ≤ ∫ t in a..b, S t :=
    intervalIntegral.integral_nonneg hab fun t ht => (hmem t (le_trans ha ht.1)).1
  exact sub_nonneg.mp ((mul_nonneg hp.1.le hi).trans
    (sensitiveExposure_le_resistantGain hp hu h₀ hx ha hab))

/-- For $\varepsilon > 0$, $\alpha, d \ge 0$, $p_r > 0$, a measurable dose in $[0, M]$ on
nonnegative time, initial fractions in the physical triangle, and any solution, the
improper integral of $S$ from zero to infinity converges to a real number at most
$(1 - R_0) / \varepsilon$.
Source: both convergence and the bound are derived here from the resistant-cell equation,
Eq. (A2) of Greene, Gevertz and Sontag (2019), and the invariant triangle of Appendix Theorem 1. -/
theorem exists_limit_sensitiveExposure {p : Params} (hp : p.Admissible)
    {M s₀ r₀ : ℝ} {u S R : ℝ → ℝ} (hu : IsDose M u) (h₀ : (s₀, r₀) ∈ triangle)
    (hx : IsSolution p u s₀ r₀ S R) :
    ∃ L : ℝ, Tendsto (fun t => ∫ z in (0 : ℝ)..t, S z) atTop (𝓝 L) ∧ L ≤ (1 - r₀) / p.ε := by
  have hmem := (exists_unique_solution hp hu h₀).2.2 S R hx
  let F (t : ℝ) := ∫ z in (0 : ℝ)..max 0 t, S z
  have hmono : Monotone F := by
    intro a b hab
    have hb := le_max_left (0 : ℝ) b
    apply intervalIntegral.integral_mono_interval le_rfl (le_max_left 0 a) (max_le_max_left 0 hab)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => (hmem z hz.1.le).1
    · exact ContinuousOn.intervalIntegrable_of_Icc hb (hx.1.mono Icc_subset_Ici_self)
  have hbound (t : ℝ) : F t ≤ (1 - r₀) / p.ε := by
    have ht := le_max_left (0 : ℝ) t
    have hg := sensitiveExposure_le_resistantGain hp hu h₀ hx le_rfl ht
    have hr : R 0 = r₀ := by simpa using (hx.2.2 0 le_rfl).2
    obtain ⟨hs, _, hv⟩ := hmem (max 0 t) ht
    rw [le_div_iff₀ hp.1]
    dsimp [F]
    linarith only [hg, hr, hs, hv]
  have hbdd : BddAbove (range F) := ⟨_, forall_mem_range.mpr hbound⟩
  refine ⟨⨆ t, F t, (tendsto_atTop_ciSup hmono hbdd).congr' ?_, ciSup_le hbound⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [F, max_eq_right ht]

/-- The first six volume observations for a purely sensitive initial tumour of size $s$:
$V(0)$, $V'_0(0)$, $V'_1(0)$, $V''_0(0)$, $V''_1(0)$, $V''_2(0)$, where the subscripts are
constant doses and derivatives are taken from the right. Defined for arbitrary real parameter
values and $s$, using `observations` with its chosen-solution convention.
Source: restriction of the designed observation vector of Greene, Gevertz and Sontag (2019),
Eq. (A13), to the six constant-dose observations through derivative order two. -/
noncomputable def constantDoseObservations (p : Params) (s : ℝ) (i : Fin 6) : ℝ :=
  observations p s (i.castLE (by decide))

-- The second derivative at a constant dose is quadratic in that dose. Its second difference
-- and its linear coefficient separate induction from cytotoxicity.
private theorem constantDose_contrasts {p : Params} (hp : p.Admissible) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    let y := constantDoseObservations p s
    y 0 = s ∧ y 1 - y 2 = s * p.d ∧
    y 3 = s * (1 - s) * (1 - 2 * s - p.ε * (1 - p.pr)) ∧
    y 5 - 2 * y 4 + y 3 = 2 * s * p.d * (p.α + p.d) ∧
    4 * y 4 - 3 * y 3 - y 5 = 2 * s * (p.d * (3 * s - 2 + p.ε) - p.α * (1 - s) * (1 - p.pr)) := by
  dsimp only
  simp only [constantDoseObservations, observations_eq hp (Ioo_subset_Icc_self hs)]
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩ <;> norm_num [Matrix.cons_val, Fin.castLE] <;> ring

/-- The first six observations identify the initial sensitive fraction and all four model
parameters. Both parameter sets have $\varepsilon > 0$, $\alpha, d \ge 0$, $p_r > 0$; the first
also has $d > 0$ and $p_r < 1$. Both tumours start purely sensitive, with initial fractions in
$(0, 1)$. If their constant-dose observations agree, the parameters and initial fractions agree.
Source: derived here from the volume derivatives of Greene, Gevertz and Sontag (2019),
Eq. (A13). Their experiment also records two third derivatives; neither is assumed here. -/
theorem identifiable_from_constant_doses {p q : Params} (hp : p.Admissible) (hq : q.Admissible)
    (hd : 0 < p.d) (hr : p.pr < 1) {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (h : constantDoseObservations p s = constantDoseObservations q t) : p = q ∧ s = t := by
  obtain ⟨p₀, pd, pk, pa, pe⟩ := constantDose_contrasts hp hs
  obtain ⟨q₀, qd, qk, qa, qe⟩ := constantDose_contrasts hq ht
  rw [h] at p₀ pd pk pa pe
  obtain rfl : s = t := p₀.symm.trans q₀
  have ed : p.d = q.d := mul_left_cancel₀ hs.1.ne' (pd.symm.trans qd)
  rw [← ed] at qa qe
  have hscale : 2 * s * p.d ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hs.1.ne') hd.ne'
  have ea : p.α = q.α := add_right_cancel (mul_left_cancel₀ hscale (pa.symm.trans qa))
  rw [← ea] at qe
  have hk := mul_left_cancel₀ (mul_ne_zero hs.1.ne' (sub_ne_zero.mpr hs.2.ne')) (pk.symm.trans qk)
  have he := mul_left_cancel₀ (mul_ne_zero two_ne_zero hs.1.ne') (pe.symm.trans qe)
  have helim : (p.ε - q.ε) * (q.ε * p.d + p.α * (1 - s) * (1 - p.pr)) = 0 := by
    linear_combination q.ε * he - p.α * (1 - s) * hk
  have hpos : 0 < q.ε * p.d + p.α * (1 - s) * (1 - p.pr) :=
    add_pos_of_pos_of_nonneg (mul_pos hq.1 hd)
      (mul_nonneg (mul_nonneg hp.2.1 (sub_nonneg.mpr hs.2.le)) (sub_nonneg.mpr hr.le))
  have ee : p.ε = q.ε := sub_eq_zero.mp ((mul_eq_zero.mp helim).resolve_right hpos.ne')
  rw [← ee] at hk
  have er : p.pr = q.pr := by
    have hprod : p.ε * (p.pr - q.pr) = 0 := by linear_combination hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hp.1.ne')
  exact ⟨Params.ext ee ea ed er, rfl⟩

end Domains.Biology.CancerGenomics.DrugInducedResistanceModel
