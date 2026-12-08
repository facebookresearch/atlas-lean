/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kermack–McKendrick epidemic with infectivity age and dose-threshold resistance

Susceptible laws, accumulated-dose identities, first-reaching infective onset, extended
cumulative limits, fixed and distributed resistance specializations of the Volterra
equation, and the basic reproduction number. The theorem records the defining laws as
hypotheses and their formulas as conclusions.

Source: Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical
Biology 92 (2026), 33, https://doi.org/10.1007/s00285-026-02348-8;
numbering as in arXiv:2409.17278, Sections 2 and 4, especially (2.3), (2.12)–(2.23),
(4.6) and (4.13); extended-limit notation is (1.5)–(1.7), and the reproduction number is
(3.4) and (4.15).
-/

@[expose] public section

namespace WantedExt.Biology.KermackMcKendrickDoseThresholdWanted

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-- The cumulative incidence response `f(y) = 1 - exp(-y)`. -/
noncomputable def doseResponse (y : ℝ) : ℝ := 1 - Real.exp (-y)

/-- The response averaged over nonnegative host resistances, with the positive part
applied before the incidence response. -/
noncomputable def resistanceResponse (ν : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ m in Ici 0, doseResponse (max (y - m) 0) ∂ν

/-- A host infected at time $r \ge 0$ with resistance $m \ge 0$ becomes infective at time
$t \ge r$: the dose $\int_r^t I(s)\,ds$ accumulated from the force of infection $I$ equals $m$ at
$t$ and stays below $m$ on $[r, t)$. The first-reaching convention distinguishes onset from later
equality on a dose plateau; zero resistance gives immediate onset. -/
def BecomesInfectiveAt (I : ℝ → ℝ) (r m t : ℝ) : Prop :=
  0 ≤ r ∧ 0 ≤ m ∧ r ≤ t ∧ (∫ s in r..t, I s) = m ∧
    ∀ u ∈ Ico r t, (∫ s in r..u, I s) < m

/-- Fixed positive resistance is a Dirac law. -/
def IsFixedResistance (ν : Measure ℝ) (m : ℝ) : Prop :=
  0 < m ∧ ν = Measure.dirac m

/-- Distributed resistance has a continuous nonnegative, normalized density on `[0, ∞)`.
Values of its real-valued extension on negative arguments are immaterial. -/
def IsDistributedResistance (ν : Measure ℝ) (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ (Ici 0) ∧ (∀ m ∈ Ici 0, 0 ≤ σ m) ∧
    IntegrableOn σ (Ici 0) ∧ (∫ m in Ici 0, σ m) = 1 ∧
    ν = (volume.restrict (Ici 0)).withDensity (fun m => ENNReal.ofReal (σ m))

/-- The extended limit of a nonnegative, nondecreasing cumulative force on `[0, ∞)`. -/
noncomputable def cumulativeLimit (J : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ENNReal.ofReal (J t)

/-- `S₀ exp(-J∞)`, with the convention `exp(-∞) = 0`. -/
noncomputable def finalSusceptibles (S₀ : ℝ) (Jinf : ℝ≥0∞) : ℝ :=
  if Jinf = ⊤ then 0 else S₀ * Real.exp (-Jinf.toReal)

/-- The basic reproduction number without resistance,
$\mathcal R_0 = S_0 \int_0^\infty P(a) \kappa(a)\,da$, as a value in $[0, \infty]$: negative values
of $S_0$ and of $P(a) \kappa(a)$ count as $0$, and it is infinite when the integral diverges. -/
noncomputable def basicReproductionNumber (S₀ : ℝ) (P κ : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal S₀ * ∫⁻ a in Ici 0, ENNReal.ofReal (P a * κ a)

/-- Local integrability of the force of infection restricts to subintervals. -/
private theorem intervalIntegrable_sub {I : ℝ → ℝ} {r t : ℝ}
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable I volume r t := by
  have ht : 0 ≤ t := le_trans hr hrt
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt]
  have h0t : IntegrableOn I (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hIint t ht)
  apply h0t.mono_set
  exact Ioc_subset_Ioc hr le_rfl

/-- Accumulated dose between two times is the difference of cumulative forces. -/
private theorem dose_eq {I J : ℝ → ℝ}
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (∫ s in r..t, I s) = J t - J r := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hIint r hr) (intervalIntegrable_sub hIint hr hrt)
  rw [hJ r hr, hJ t (le_trans hr hrt)]
  linear_combination hadd

/-- The cumulative force of infection is nonnegative on `[0, ∞)`. -/
private theorem J_nonneg {I J : ℝ → ℝ}
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ J t := by
  rw [hJ t ht]
  apply intervalIntegral.integral_nonneg ht
  intro u hu
  rw [mem_Icc] at hu
  exact hI u hu.1

/-- The cumulative force of infection is nondecreasing on `[0, ∞)`. -/
private theorem J_monoOn {I J : ℝ → ℝ}
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s) :
    MonotoneOn J (Ici 0) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  have h : (∫ s in x..y, I s) = J y - J x := dose_eq hIint hJ hx hxy
  have hnn : 0 ≤ ∫ s in x..y, I s := by
    apply intervalIntegral.integral_nonneg hxy
    intro u hu
    rw [mem_Icc] at hu
    exact hI u (le_trans hx hu.1)
  linarith

/-- The zero set of `S` in a compact initial segment is closed. -/
private theorem isClosed_zeros {S : ℝ → ℝ} {T : ℝ}
    (hScont : ContinuousOn S (Ici 0)) :
    IsClosed { t ∈ Icc 0 T | S t = 0 } := by
  have h1 : IsClosed (Ici 0 ∩ S ⁻¹' {0}) :=
    hScont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have h2 : { t ∈ Icc 0 T | S t = 0 } = (Ici 0 ∩ S ⁻¹' {0}) ∩ Icc 0 T := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨⟨hx0, hxT⟩, hSx⟩
      exact ⟨⟨hx0, hSx⟩, hx0, hxT⟩
    · rintro ⟨⟨hx0, hSx⟩, _, hxT⟩
      exact ⟨⟨hx0, hxT⟩, hSx⟩
  rw [h2]
  exact h1.inter isClosed_Icc

/-- The cumulative force vanishes as time tends to `0` from the right. -/
private theorem tendsto_J_nhdsWithin {I J : ℝ → ℝ}
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s) :
    Tendsto J (𝓝[Ioi 0] 0) (𝓝 0) := by
  have hIae : AEStronglyMeasurable I (volume.restrict (uIoc 0 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (hIint 1 zero_le_one).aestronglyMeasurable
  have hGcont : ContinuousAt
      (fun s => ∫ t in 0..1, (Ioc 0 s).indicator I t ∂volume) 0 := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (X := ℝ) (E := ℝ) (μ := volume) (x₀ := 0) (a := 0) (b := 1)
      (F := fun (s : ℝ) (t : ℝ) => (Ioc 0 s).indicator I t)
      (bound := fun t => ‖I t‖) ?_ ?_ ?_ ?_
    · apply Eventually.of_forall
      intro s
      exact hIae.indicator measurableSet_Ioc
    · apply Eventually.of_forall
      intro s
      apply Eventually.of_forall
      intro t _
      change ‖(Ioc 0 s).indicator I t‖ ≤ ‖I t‖
      by_cases ht : t ∈ Ioc 0 s
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        simp
    · exact (hIint 1 zero_le_one).norm
    · apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le zero_le_one, mem_Ioc] at ht
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ), (Ioc 0 s).indicator I t = 0 := by
        filter_upwards [eventually_lt_nhds ht.1] with s hs
        apply Set.indicator_of_notMem _ I
        rw [mem_Ioc]
        exact fun h => not_le_of_gt hs h.2
      have h0 : (fun s => (Ioc 0 s).indicator I t) 0 = 0 := by
        change (Ioc 0 0).indicator I t = 0
        rw [Set.Ioc_self]
        exact Set.indicator_of_notMem (by simp) I
      change Tendsto (fun s => (Ioc 0 s).indicator I t) (𝓝 0)
        (𝓝 ((fun s => (Ioc 0 s).indicator I t) 0))
      rw [h0]
      exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
  have hG0 : (fun s => ∫ t in 0..1, (Ioc 0 s).indicator I t ∂volume) 0 = 0 := by
    change (∫ t in 0..1, (Ioc 0 0).indicator I t ∂volume) = 0
    rw [Set.Ioc_self, Set.indicator_empty]
    simp
  have hGJ : (fun s => ∫ t in 0..1, (Ioc 0 s).indicator I t ∂volume)
      =ᶠ[𝓝[Ioi 0] 0] J := by
    have hlt : ∀ᶠ s in 𝓝[Ioi 0] (0 : ℝ), s < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs1 hs0
    rw [mem_Ioi] at hs0
    have hs0' : 0 ≤ s := le_of_lt hs0
    have hs1' : s ≤ 1 := le_of_lt hs1
    have e1 : (fun t => (Ioc 0 s).indicator I t) = (Ioc 0 s).indicator I := rfl
    have hcap : Ioc 0 1 ∩ Ioc 0 s = Ioc 0 s :=
      Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc le_rfl hs1')
    change (∫ t in 0..1, (Ioc 0 s).indicator I t ∂volume) = J s
    rw [hJ s hs0', intervalIntegral.integral_of_le zero_le_one, e1,
      ← integral_indicator measurableSet_Ioc, Set.indicator_indicator,
      integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc), hcap,
      ← intervalIntegral.integral_of_le hs0']
  have hlim : Tendsto (fun s => ∫ t in 0..1, (Ioc 0 s).indicator I t ∂volume)
      (𝓝[Ioi 0] 0) (𝓝 0) := by
    have h : Tendsto (fun s => ∫ t in 0..1, (Ioc 0 s).indicator I t ∂volume)
        (𝓝[Ioi 0] 0)
        (𝓝 ((fun s => ∫ t in 0..1, (Ioc 0 s).indicator I t ∂volume) 0)) :=
      hGcont.continuousWithinAt
    rw [hG0] at h
    exact h
  exact Tendsto.congr' hGJ hlim

/-- Susceptibles stay nonnegative: past the last zero, the differential law forces growth. -/
private theorem S_nonneg {S I : ℝ → ℝ}
    (hS₀ : 0 ≤ S 0) (hScont : ContinuousOn S (Ici 0))
    (hSderiv : ∀ t, 0 < t → HasDerivAt S (-(S t * I t)) t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) :
    ∀ s ∈ Ici 0, 0 ≤ S s := by
  by_contra hneg
  push Not at hneg
  obtain ⟨t₁, ht₁mem, ht₁neg⟩ := hneg
  rw [mem_Ici] at ht₁mem
  set Z : Set ℝ := { t ∈ Icc 0 t₁ | S t = 0 } with hZ
  have hZne : Z.Nonempty := by
    by_cases hS0 : S 0 = 0
    · refine ⟨0, ?_⟩
      change (0 : ℝ) ∈ Icc 0 t₁ ∧ S 0 = 0
      exact ⟨⟨le_rfl, ht₁mem⟩, hS0⟩
    · have hS0pos : 0 < S 0 := lt_of_le_of_ne' hS₀ hS0
      have hcont : ContinuousOn S (Icc 0 t₁) := hScont.mono Icc_subset_Ici_self
      have hmem : (0 : ℝ) ∈ Ioo (S t₁) (S 0) := ⟨ht₁neg, hS0pos⟩
      have hsub := intermediate_value_Ioo' ht₁mem hcont
      obtain ⟨c, hcIoo, hcS⟩ := hsub hmem
      refine ⟨c, ?_⟩
      change c ∈ Icc 0 t₁ ∧ S c = 0
      rw [mem_Ioo] at hcIoo
      exact ⟨⟨le_of_lt hcIoo.1, le_of_lt hcIoo.2⟩, hcS⟩
  have hZcl : IsClosed Z := isClosed_zeros hScont
  have hZbdd : BddAbove Z := by
    refine ⟨t₁, fun b hb => ?_⟩
    have hb' : b ∈ Icc 0 t₁ ∧ S b = 0 := hb
    exact (mem_Icc.mp hb'.1).2
  set a : ℝ := sSup Z with ha
  have haZ : a ∈ Z := IsClosed.csSup_mem hZcl hZne hZbdd
  have ha' : a ∈ Icc 0 t₁ ∧ S a = 0 := haZ
  have hat₁ : a ≤ t₁ := csSup_le hZne (fun b hb => by
    have hb' : b ∈ Icc 0 t₁ ∧ S b = 0 := hb
    exact (mem_Icc.mp hb'.1).2)
  have hane : a ≠ t₁ := by
    intro hcon
    rw [hcon] at ha'
    linarith [ha'.2]
  have halt : a < t₁ := lt_of_le_of_ne hat₁ hane
  have ha0 : 0 ≤ a := (mem_Icc.mp ha'.1).1
  have hneg : ∀ u ∈ Ioo a t₁, S u < 0 := by
    intro u hu
    rw [mem_Ioo] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hune : S u ≠ 0 := by
      intro hSu
      have huZ : u ∈ Z := by
        change u ∈ Icc 0 t₁ ∧ S u = 0
        exact ⟨⟨le_trans ha0 (le_of_lt hu1), le_of_lt hu2⟩, hSu⟩
      have hau : u ≤ a := le_csSup hZbdd huZ
      linarith
    by_contra hnn
    push Not at hnn
    have hupos : 0 < S u := lt_of_le_of_ne' hnn hune
    have hu0 : 0 ≤ u := le_trans ha0 (le_of_lt hu1)
    have hsub : Icc u t₁ ⊆ Ici 0 :=
      Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hu0)
    have hcont : ContinuousOn S (Icc u t₁) := hScont.mono hsub
    have hmem : (0 : ℝ) ∈ Ioo (S t₁) (S u) := ⟨ht₁neg, hupos⟩
    have hsub2 := intermediate_value_Ioo' (le_of_lt hu2) hcont
    obtain ⟨c, hcIoo, hcS⟩ := hsub2 hmem
    rw [mem_Ioo] at hcIoo
    obtain ⟨hc1, hc2⟩ := hcIoo
    have hcZ : c ∈ Z := by
      change c ∈ Icc 0 t₁ ∧ S c = 0
      exact ⟨⟨le_trans hu0 (le_of_lt hc1), le_of_lt hc2⟩, hcS⟩
    have hca : c ≤ a := le_csSup hZbdd hcZ
    linarith
  obtain ⟨c, hcIoo, hceq⟩ := exists_hasDerivAt_eq_slope S (fun t => -(S t * I t))
    halt (hScont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha0)))
    (fun x hx => hSderiv x (lt_of_le_of_lt ha0 (mem_Ioo.mp hx).1))
  have hSc : S c < 0 := hneg c hcIoo
  have hc0 : 0 ≤ c := le_trans ha0 (le_of_lt (mem_Ioo.mp hcIoo).1)
  have hIc : 0 ≤ I c := hI c hc0
  have hceq' : -(S c * I c) = (S t₁ - S a) / (t₁ - a) := hceq
  have hSa : S a = 0 := ha'.2
  have hpos : 0 ≤ -(S c * I c) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hSc) hIc)
  have hneg2 : (S t₁ - S a) / (t₁ - a) < 0 := by
    have hnum : S t₁ - S a < 0 := by
      rw [hSa, sub_zero]
      exact ht₁neg
    exact div_neg_of_neg_of_pos hnum (sub_pos.mpr halt)
  linarith [hceq', hpos, hneg2]

/-- Where `S` does not vanish on `(0, t]`, the differential law integrates to the
exponential formula. -/
private theorem S_eq_of_ne {S I J : ℝ → ℝ} {t : ℝ}
    (hScont : ContinuousOn S (Ici 0))
    (hSderiv : ∀ t, 0 < t → HasDerivAt S (-(S t * I t)) t)
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s)
    (hSnn : ∀ s ∈ Ici 0, 0 ≤ S s)
    (ht : 0 < t) (hne : ∀ s ∈ Ioc 0 t, S s ≠ 0) :
    S t = S 0 * Real.exp (-J t) := by
  have hmem : ∀ s ∈ Ioc 0 t, s ∈ Ici 0 := by
    intro s hs
    exact mem_Ici.mpr (le_of_lt (mem_Ioc.mp hs).1)
  have hpos : ∀ s ∈ Ioc 0 t, 0 < S s := fun s hs =>
    lt_of_le_of_ne' (hSnn s (hmem s hs)) (hne s hs)
  have hlog : ∀ s ∈ Ioc 0 t, Real.log (S t) - Real.log (S s) = -(J t - J s) := by
    intro s hs
    rw [mem_Ioc] at hs
    obtain ⟨hs0, hst⟩ := hs
    have hsnn : 0 ≤ s := le_of_lt hs0
    have hderiv : ∀ x ∈ uIcc s t,
        HasDerivAt (fun x => Real.log (S x)) (-I x) x := by
      rw [uIcc_of_le hst]
      intro x hx
      rw [mem_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hs0 hx.1
      have hxne : S x ≠ 0 := hne x ⟨hx0, hx.2⟩
      have h := (hSderiv x hx0).log hxne
      have heq : (-(S x * I x)) / S x = -I x := by
        rw [div_eq_iff hxne]
        ring
      rw [heq] at h
      exact h
    have hint : IntervalIntegrable (fun x => -I x) volume s t :=
      (intervalIntegrable_sub hIint hsnn hst).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hdose : (∫ y in s..t, I y) = J t - J s := dose_eq hIint hJ hsnn hst
    have hftc2 : (∫ y in s..t, -I y) = Real.log (S t) - Real.log (S s) := hftc
    have hint2 : (∫ y in s..t, -I y) = -(∫ y in s..t, I y) :=
      intervalIntegral.integral_neg
    rw [hint2, hdose] at hftc2
    exact hftc2.symm
  have hexp : ∀ s ∈ Ioc 0 t, S t = S s * Real.exp (-(J t - J s)) := by
    intro s hs
    have h1 := hlog s hs
    have hSs : 0 < S s := hpos s hs
    have hSt : 0 < S t := hpos t ⟨ht, le_rfl⟩
    have h2 : Real.exp (Real.log (S t) - Real.log (S s)) =
        Real.exp (-(J t - J s)) := by
      rw [h1]
    rw [Real.exp_sub, Real.exp_log hSt, Real.exp_log hSs] at h2
    have hSsne : S s ≠ 0 := ne_of_gt hSs
    rw [div_eq_iff hSsne] at h2
    exact h2.trans (mul_comm _ _)
  have hSlim : Tendsto S (𝓝[Ioi 0] 0) (𝓝 (S 0)) := by
    have h : Tendsto S (𝓝[Ici 0] 0) (𝓝 (S 0)) := hScont 0 (mem_Ici.mpr le_rfl)
    exact h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hJlim : Tendsto J (𝓝[Ioi 0] 0) (𝓝 0) := tendsto_J_nhdsWithin hIint hJ
  have hRHS : Tendsto (fun s => S s * Real.exp (-(J t - J s))) (𝓝[Ioi 0] 0)
      (𝓝 (S 0 * Real.exp (-J t))) := by
    have hsub : Tendsto (fun s => J t - J s) (𝓝[Ioi 0] 0) (𝓝 (J t - 0)) :=
      tendsto_const_nhds.sub hJlim
    have hneg : Tendsto (fun s => -(J t - J s)) (𝓝[Ioi 0] 0) (𝓝 (-(J t - 0))) :=
      hsub.neg
    have hexpT : Tendsto (fun s => Real.exp (-(J t - J s))) (𝓝[Ioi 0] 0)
        (𝓝 (Real.exp (-(J t - 0)))) :=
      (Real.continuous_exp.tendsto _).comp hneg
    have hmul := hSlim.mul hexpT
    simpa [sub_zero] using hmul
  have heq : (fun (_ : ℝ) => S t) =ᶠ[𝓝[Ioi 0] 0]
      (fun s => S s * Real.exp (-(J t - J s))) := by
    have hlt : ∀ᶠ s in 𝓝[Ioi 0] (0 : ℝ), s < t :=
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlt, self_mem_nhdsWithin] with s hs1 hs0
    rw [mem_Ioi] at hs0
    exact hexp s ⟨hs0, le_of_lt hs1⟩
  have hconst : Tendsto (fun (_ : ℝ) => S t) (𝓝[Ioi 0] 0)
      (𝓝 (S 0 * Real.exp (-J t))) :=
    Tendsto.congr' (Filter.EventuallyEq.symm heq) hRHS
  have hconst2 : Tendsto (fun (_ : ℝ) => S t) (𝓝[Ioi 0] 0) (𝓝 (S t)) :=
    tendsto_const_nhds
  exact (tendsto_nhds_unique hconst hconst2).symm

/-- A nonnegative nondecreasing cumulative force converges to its extended limit. -/
private theorem tendsto_cumulative {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Ici 0)) :
    Tendsto (fun t => ENNReal.ofReal (F t)) atTop (𝓝 (cumulativeLimit F)) := by
  have hgm : Monotone (fun t : ℝ≥0 => ENNReal.ofReal (F t)) := by
    intro a b hab
    apply ENNReal.ofReal_le_ofReal
    exact hmono (mem_Ici.mpr (NNReal.coe_nonneg a))
      (mem_Ici.mpr (NNReal.coe_nonneg b)) (NNReal.coe_le_coe.mpr hab)
  have hsup : Tendsto (fun t : ℝ≥0 => ENNReal.ofReal (F t)) atTop
      (𝓝 (⨆ (i : ℝ≥0), ENNReal.ofReal (F i))) :=
    tendsto_atTop_ciSup hgm ⟨⊤, fun _ _ => le_top⟩
  have hc : Tendsto (fun t : ℝ => (⟨max t 0, le_max_right _ _⟩ : ℝ≥0))
      atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b : ℝ)] with t ht
    apply NNReal.coe_le_coe.mpr
    change (b : ℝ) ≤ max t 0
    exact le_trans ht (le_max_left _ _)
  have hcomp := hsup.comp hc
  have heq : ((fun t : ℝ≥0 => ENNReal.ofReal (F t)) ∘
      (fun t : ℝ => (⟨max t 0, le_max_right _ _⟩ : ℝ≥0)))
      =ᶠ[atTop] (fun t => ENNReal.ofReal (F t)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change ENNReal.ofReal (F (max t 0)) = ENNReal.ofReal (F t)
    rw [max_eq_left ht]
  have hfin := Tendsto.congr' heq hcomp
  simpa [cumulativeLimit] using hfin

set_option linter.unusedVariables false in
/-- **Kermack–McKendrick epidemic with infectivity age and dose-threshold resistance.**
`I` denotes force of infection. The susceptible differential law and the definition of
cumulative force give `S(t) = S(0) exp(-J(t))`; accumulated dose between infection and onset
is `J(t) - J(r)`. The Volterra equation averages the thresholded incidence over the
probability law `ν`, and specializes to fixed positive resistance and to a continuous
resistance density. The cumulative forces have extended limits, and the susceptible limit
is `S(0) exp(-J∞)`. The reproduction number is defined without imposing global integrability.

This statement records the defining laws as hypotheses and their formulas as conclusions;
it asserts no existence or final-size threshold theorem. All time and age conditions concern
`[0, ∞)`, with the differential law on its interior. Continuity of `S` at the initial time
and local integrability make the integrated differential law meaningful. The integral
hypotheses explicitly rule out undefined Bochner integrals. Survival normalization `P(0)=1`
and continuity of `J₀` are as in Section 2.1 and after (2.23), respectively. Onset uses the
first-reaching convention at a possible dose plateau.

Source: Joan Ponce and Horst R. Thieme, "A Kermack–McKendrick type epidemic model with double
threshold phenomenon (and a possible application to Covid-19)", Journal of Mathematical
Biology 92 (2026), 33, https://doi.org/10.1007/s00285-026-02348-8;
numbering as in arXiv:2409.17278, Sections 2 and 4, especially (2.3), (2.12)–(2.23),
(4.6) and (4.13); extended-limit notation is (1.5)–(1.7), and the reproduction number is
(3.4) and (4.15). -/
public theorem dose_threshold_epidemic
    (S I J J₀ P κ : ℝ → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hνsupport : ν (Iio 0) = 0)
    (hS₀ : 0 ≤ S 0) (hScont : ContinuousOn S (Ici 0))
    (hSderiv : ∀ t, 0 < t → HasDerivAt S (-(S t * I t)) t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hIint : ∀ t, 0 ≤ t → IntervalIntegrable I volume 0 t)
    (hJ : ∀ t, 0 ≤ t → J t = ∫ s in 0..t, I s)
    (hP : ∀ a, 0 ≤ a → 0 ≤ P a ∧ P a ≤ 1)
    (hPmono : AntitoneOn P (Ici 0)) (hP₀ : P 0 = 1)
    (hκmeas : AEStronglyMeasurable κ (volume.restrict (Ici 0)))
    (hκnonneg : ∀ᵐ a ∂volume.restrict (Ici 0), 0 ≤ κ a)
    (hκbounded : eLpNormEssSup κ (volume.restrict (Ici 0)) < ⊤)
    (hJ₀cont : ContinuousOn J₀ (Ici 0))
    (hJ₀mono : MonotoneOn J₀ (Ici 0)) (hJ₀zero : J₀ 0 = 0)
    (hνint : ∀ y, 0 ≤ y →
      IntegrableOn (fun m => doseResponse (max (y - m) 0)) (Ici 0) ν)
    (hvolterraInt : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun a => S 0 * resistanceResponse ν (J (t - a)) * P a * κ a) volume 0 t)
    (hvolterra : ∀ t, 0 ≤ t →
      J t = (∫ a in 0..t, S 0 * resistanceResponse ν (J (t - a)) * P a * κ a) + J₀ t) :
    (∀ t, 0 ≤ t → S t = S 0 * Real.exp (-J t)) ∧
    (∀ r t, 0 ≤ r → r ≤ t → (∫ s in r..t, I s) = J t - J r) ∧
    (∀ r m t, BecomesInfectiveAt I r m t ↔
      0 ≤ r ∧ 0 ≤ m ∧ r ≤ t ∧ J t - J r = m ∧
        ∀ u ∈ Ico r t, J u - J r < m) ∧
    Tendsto (fun t => ENNReal.ofReal (J₀ t)) atTop (𝓝 (cumulativeLimit J₀)) ∧
    Tendsto (fun t => ENNReal.ofReal (J t)) atTop (𝓝 (cumulativeLimit J)) ∧
    Tendsto S atTop (𝓝 (finalSusceptibles (S 0) (cumulativeLimit J))) ∧
    (∀ m, IsFixedResistance ν m → ∀ t, 0 ≤ t →
      J t = (∫ a in 0..t,
        S 0 * doseResponse (max (J (t - a) - m) 0) * P a * κ a) + J₀ t) ∧
    (∀ σ, IsDistributedResistance ν σ → ∀ t, 0 ≤ t →
      J t = (∫ a in 0..t,
        S 0 * (∫ m in Ici 0, doseResponse (max (J (t - a) - m) 0) * σ m) *
          P a * κ a) + J₀ t) ∧
    (IntegrableOn (fun a => P a * κ a) (Ici 0) →
      basicReproductionNumber (S 0) P κ =
        ENNReal.ofReal (S 0 * ∫ a in Ici 0, P a * κ a)) := by
  have hSnn : ∀ s ∈ Ici 0, 0 ≤ S s := S_nonneg hS₀ hScont hSderiv hI
  have hJ0 : J 0 = 0 := by
    rw [hJ 0 le_rfl]
    exact intervalIntegral.integral_same
  have hJmono : MonotoneOn J (Ici 0) := J_monoOn hI hIint hJ
  have hSformula : ∀ t, 0 ≤ t → S t = S 0 * Real.exp (-J t) := by
    intro t ht
    by_cases hS0 : S 0 = 0
    · have hanti : AntitoneOn S (Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hScont
        · rw [interior_Ici]
          intro x hx
          rw [mem_Ioi] at hx
          exact (hSderiv x hx).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici, mem_Ioi] at hx
          have hder : deriv S x = -(S x * I x) := (hSderiv x hx).deriv
          rw [hder]
          have hSx : 0 ≤ S x := hSnn x (mem_Ici.mpr (le_of_lt hx))
          have hIx : 0 ≤ I x := hI x (le_of_lt hx)
          exact neg_nonpos.mpr (mul_nonneg hSx hIx)
      have hle : S t ≤ S 0 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have hge : 0 ≤ S t := hSnn t (mem_Ici.mpr ht)
      rw [hS0] at hle ⊢
      have hSeq : S t = 0 := le_antisymm hle hge
      rw [hSeq]
      simp
    · have hS0pos : 0 < S 0 := lt_of_le_of_ne' hS₀ hS0
      have hnozero : ∀ u, 0 < u → S u ≠ 0 := by
        intro u hu hcon
        set Z : Set ℝ := { tt ∈ Icc 0 u | S tt = 0 } with hZ
        have hZne : Z.Nonempty := by
          refine ⟨u, ?_⟩
          change u ∈ Icc 0 u ∧ S u = 0
          exact ⟨⟨le_of_lt hu, le_rfl⟩, hcon⟩
        have hZcl : IsClosed Z := isClosed_zeros hScont
        have hZbdd : BddBelow Z := by
          refine ⟨0, fun b hb => ?_⟩
          have hb' : b ∈ Icc 0 u ∧ S b = 0 := hb
          exact (mem_Icc.mp hb'.1).1
        set a : ℝ := sInf Z with ha
        have haZ : a ∈ Z := IsClosed.csInf_mem hZcl hZne hZbdd
        have ha' : a ∈ Icc 0 u ∧ S a = 0 := haZ
        have ha0 : 0 < a := by
          have hcont0 : ContinuousWithinAt S (Ici 0) 0 :=
            hScont 0 (mem_Ici.mpr le_rfl)
          have hT : Tendsto S (𝓝[Ici 0] (0 : ℝ)) (𝓝 (S 0)) := hcont0
          have hev : ∀ᶠ x in 𝓝[Ici 0] (0 : ℝ), 0 < S x :=
            hT.eventually (Ioi_mem_nhds hS0pos)
          have hev2 : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ Ici 0 → 0 < S x :=
            eventually_nhdsWithin_iff.mp hev
          obtain ⟨δ, hδpos, hδsub⟩ := Metric.mem_nhds_iff.mp hev2
          have hall : ∀ z ∈ Z, δ ≤ z := by
            intro z hz
            have hz' : z ∈ Icc 0 u ∧ S z = 0 := hz
            have hz0 : 0 ≤ z := (mem_Icc.mp hz'.1).1
            by_contra hlt
            push Not at hlt
            have hzball : z ∈ Metric.ball (0 : ℝ) δ := by
              rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
                abs_of_nonneg hz0]
              exact hlt
            have hmem := hδsub hzball
            have hSz : 0 < S z := hmem (mem_Ici.mpr hz0)
            linarith [hz'.2]
          have hδa : δ ≤ a := le_csInf hZne hall
          exact lt_of_lt_of_le hδpos hδa
        have hau : a ≤ u := csInf_le hZbdd (by
          change u ∈ Icc 0 u ∧ S u = 0
          exact ⟨⟨le_of_lt hu, le_rfl⟩, hcon⟩)
        have haIci : a ∈ Ici 0 := mem_Ici.mpr (le_of_lt ha0)
        have heq : ∀ v ∈ Ioo (0 : ℝ) a, S v = S 0 * Real.exp (-J v) := by
          intro v hv
          rw [mem_Ioo] at hv
          obtain ⟨hv0, hva⟩ := hv
          apply S_eq_of_ne hScont hSderiv hIint hJ hSnn hv0
          intro s hs
          rw [mem_Ioc] at hs
          obtain ⟨hs0, hsv⟩ := hs
          intro hSs
          have hsZ : s ∈ Z := by
            change s ∈ Icc 0 u ∧ S s = 0
            exact ⟨⟨le_of_lt hs0, le_trans hsv (le_trans (le_of_lt hva) hau)⟩,
              hSs⟩
          have hsa : a ≤ s := csInf_le hZbdd hsZ
          linarith
        set c : ℝ := S 0 * Real.exp (-J a) with hc
        have hcpos : 0 < c := mul_pos hS0pos (Real.exp_pos _)
        have h2pos : (0:ℝ) < a / 2 := by linarith [ha0]
        have hfrac : ∀ n : ℕ, 0 < (a / 2) / ((n : ℝ) + 1) := by
          intro n
          apply div_pos h2pos
          have hnn : (0:ℝ) ≤ (n : ℝ) := by positivity
          linarith
        set w : ℕ → ℝ := fun n => a - (a / 2) / ((n : ℝ) + 1) with hw
        have hwmem : ∀ n, w n ∈ Ioc (0:ℝ) a := by
          intro n
          have hn1 : (1:ℝ) ≤ (n : ℝ) + 1 := by
            have hnn : (0:ℝ) ≤ (n : ℝ) := by positivity
            linarith
          have hle : (a / 2) / ((n : ℝ) + 1) ≤ a / 2 := by
            rw [div_le_iff₀ (by positivity : (0:ℝ) < (n : ℝ) + 1)]
            calc a / 2 = (a / 2) * 1 := (mul_one _).symm
              _ ≤ (a / 2) * ((n : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hn1 (le_of_lt h2pos)
          constructor
          · change 0 < a - (a / 2) / ((n : ℝ) + 1)
            linarith [hle, h2pos]
          · change a - (a / 2) / ((n : ℝ) + 1) ≤ a
            linarith [hfrac n]
        have hwIci : ∀ n, w n ∈ Ici 0 := by
          intro n
          exact mem_Ici.mpr (le_of_lt (mem_Ioc.mp (hwmem n)).1)
        have hwlim : Tendsto w atTop (𝓝 a) := by
          have h1 : Tendsto (fun n : ℕ => (1:ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h2 : Tendsto (fun n : ℕ => (a / 2) * ((1:ℝ) / ((n : ℝ) + 1)))
              atTop (𝓝 ((a / 2) * 0)) := tendsto_const_nhds.mul h1
          have h3 : Tendsto
              (fun n : ℕ => a - (a / 2) * ((1:ℝ) / ((n : ℝ) + 1))) atTop
              (𝓝 a) := by
            have h4 : Tendsto
                (fun n : ℕ => a - (a / 2) * ((1:ℝ) / ((n : ℝ) + 1))) atTop
                (𝓝 (a - (a / 2) * 0)) := tendsto_const_nhds.sub h2
            simpa using h4
          have heqw : w =
              fun n : ℕ => a - (a / 2) * ((1:ℝ) / ((n : ℝ) + 1)) := by
            funext n
            change a - (a / 2) / ((n : ℝ) + 1) = _
            rw [div_eq_mul_one_div]
          rw [heqw]
          exact h3
        have hSu : Tendsto (S ∘ w) atTop (𝓝 (S a)) := by
          have hwith : Tendsto w atTop (𝓝[Ici 0] a) :=
            tendsto_nhdsWithin_iff.mpr ⟨hwlim, Eventually.of_forall hwIci⟩
          have hSct : Tendsto S (𝓝[Ici 0] a) (𝓝 (S a)) := hScont a haIci
          exact hSct.comp hwith
        have hge : ∀ n, c ≤ S (w n) := by
          intro n
          have hwn := hwmem n
          rw [mem_Ioc] at hwn
          obtain ⟨hw0, hwa⟩ := hwn
          have hwnea : w n ≠ a := by
            have hfr := hfrac n
            have hwn' : w n = a - (a / 2) / ((n : ℝ) + 1) := rfl
            rw [hwn']
            exact ne_of_lt (by linarith)
          have heqv := heq (w n) ⟨hw0, lt_of_le_of_ne hwa hwnea⟩
          have hJle : J (w n) ≤ J a := hJmono (hwIci n) haIci hwa
          have hexple : Real.exp (-J a) ≤ Real.exp (-J (w n)) :=
            Real.exp_le_exp.mpr (neg_le_neg hJle)
          calc c = S 0 * Real.exp (-J a) := rfl
            _ ≤ S 0 * Real.exp (-J (w n)) :=
              mul_le_mul_of_nonneg_left hexple (le_of_lt hS0pos)
            _ = S (w n) := heqv.symm
        have hSa_ge : c ≤ S a := ge_of_tendsto hSu (Eventually.of_forall hge)
        have hSa0 : S a = 0 := ha'.2
        linarith [hcpos, hSa_ge]
      by_cases ht0 : t = 0
      · subst ht0
        rw [hJ0]
        simp
      · have htp : 0 < t := lt_of_le_of_ne' ht ht0
        apply S_eq_of_ne hScont hSderiv hIint hJ hSnn htp
        intro s hs
        rw [mem_Ioc] at hs
        exact hnozero s hs.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hSformula
  · intro r t hr hrt
    exact dose_eq hIint hJ hr hrt
  · intro r m t
    unfold BecomesInfectiveAt
    constructor
    · rintro ⟨hr, hm, hrt, hd, hplat⟩
      refine ⟨hr, hm, hrt, ?_, ?_⟩
      · rw [← hd]
        exact (dose_eq hIint hJ hr hrt).symm
      · intro u hu
        have hru : r ≤ u := (mem_Ico.mp hu).1
        have h := dose_eq hIint hJ hr hru
        have hp := hplat u hu
        rw [← h]
        exact hp
    · rintro ⟨hr, hm, hrt, hd, hplat⟩
      refine ⟨hr, hm, hrt, ?_, ?_⟩
      · rw [dose_eq hIint hJ hr hrt]
        exact hd
      · intro u hu
        have hru : r ≤ u := (mem_Ico.mp hu).1
        rw [dose_eq hIint hJ hr hru]
        exact hplat u hu
  · exact tendsto_cumulative hJ₀mono
  · exact tendsto_cumulative hJmono
  · have hEq : (fun t => S 0 * Real.exp (-J t)) =ᶠ[atTop] S := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hSformula t ht).symm
    have hlimJ : Tendsto (fun t => ENNReal.ofReal (J t)) atTop
        (𝓝 (cumulativeLimit J)) := tendsto_cumulative hJmono
    have hJnn' : ∀ t, 0 ≤ t → 0 ≤ J t := fun t ht => J_nonneg hI hJ ht
    by_cases htop : cumulativeLimit J = ⊤
    · have hfin : finalSusceptibles (S 0) (cumulativeLimit J) = 0 := by
        unfold finalSusceptibles
        rw [ite_eq_left htop]
      rw [hfin]
      have hJtop : Tendsto J atTop atTop := by
        rw [tendsto_atTop]
        intro M
        have hmem : Set.Ici (ENNReal.ofReal M) ∈ 𝓝 (⊤ : ℝ≥0∞) :=
          Filter.mem_of_superset (Ioi_mem_nhds ENNReal.ofReal_lt_top)
            Set.Ioi_subset_Ici_self
        rw [htop] at hlimJ
        have hev := hlimJ.eventually hmem
        filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with t ht0 htge
        have hJt := hJnn' t htge
        exact (ENNReal.ofReal_le_ofReal_iff hJt).mp (Set.mem_Ici.mp ht0)
      have hexp : Tendsto (fun t => Real.exp (-J t)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hJtop
      have hmul : Tendsto (fun t => S 0 * Real.exp (-J t)) atTop
          (𝓝 (S 0 * 0)) := tendsto_const_nhds.mul hexp
      rw [mul_zero] at hmul
      exact Tendsto.congr' hEq hmul
    · have hfin : finalSusceptibles (S 0) (cumulativeLimit J) =
          S 0 * Real.exp (-(cumulativeLimit J).toReal) := by
        unfold finalSusceptibles
        rw [ite_eq_right htop]
      rw [hfin]
      have hJto : Tendsto J atTop (𝓝 (cumulativeLimit J).toReal) := by
        have hEqJ : (fun t => ENNReal.toReal (ENNReal.ofReal (J t)))
            =ᶠ[atTop] J := by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact ENNReal.toReal_ofReal (hJnn' t ht)
        have hcomp : Tendsto
            (fun t => ENNReal.toReal (ENNReal.ofReal (J t))) atTop
            (𝓝 (cumulativeLimit J).toReal) :=
          (ENNReal.continuousAt_toReal htop).tendsto.comp hlimJ
        exact Tendsto.congr' hEqJ hcomp
      have hexp : Tendsto (fun t => Real.exp (-J t)) atTop
          (𝓝 (Real.exp (-(cumulativeLimit J).toReal))) :=
        (Real.continuous_exp.tendsto _).comp hJto.neg
      have hmul : Tendsto (fun t => S 0 * Real.exp (-J t)) atTop
          (𝓝 (S 0 * Real.exp (-(cumulativeLimit J).toReal))) :=
        tendsto_const_nhds.mul hexp
      exact Tendsto.congr' hEq hmul
  · intro m hm t ht
    classical
    obtain ⟨hmpos, rfl⟩ := hm
    rw [hvolterra t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro a _
    congr 1
    simp only [resistanceResponse]
    rw [setIntegral_dirac, ite_eq_left (mem_Ici.mpr hmpos.le)]
  · intro σ hσ t ht
    obtain ⟨hcont, hnn, hint, hnorm, rfl⟩ := hσ
    rw [hvolterra t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro a _
    have haemeas : AEMeasurable (fun m => ENNReal.ofReal (σ m))
        ((volume.restrict (Ici 0)).restrict (Ici 0)) := by
      rw [Measure.restrict_restrict measurableSet_Ici, inter_self]
      exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
        (hcont.aestronglyMeasurable measurableSet_Ici)).aemeasurable
    have htop : ∀ᵐ x ∂((volume.restrict (Ici 0)).restrict (Ici 0)),
        (fun m => ENNReal.ofReal (σ m)) x < ⊤ :=
      Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
    have hwd := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (μ := volume.restrict (Ici 0)) (s := Ici 0)
      (f := fun m => ENNReal.ofReal (σ m)) haemeas htop
      (fun m => doseResponse (max (J (t - a) - m) 0)) measurableSet_Ici
    have hbase : (∫ m in Ici 0, (ENNReal.ofReal (σ m)).toReal •
          doseResponse (max (J (t - a) - m) 0) ∂(volume.restrict (Ici 0))) =
        ∫ m in Ici 0, (ENNReal.ofReal (σ m)).toReal •
          doseResponse (max (J (t - a) - m) 0) ∂volume := by
      rw [Measure.restrict_restrict measurableSet_Ici, inter_self]
    have hmeas : (∫ m in Ici 0, (ENNReal.ofReal (σ m)).toReal •
          doseResponse (max (J (t - a) - m) 0) ∂(volume.restrict (Ici 0))) =
        ∫ m in Ici 0, doseResponse (max (J (t - a) - m) 0) * σ m ∂volume := by
      rw [hbase]
      apply setIntegral_congr_ae measurableSet_Ici
      apply Eventually.of_forall
      intro m hm
      rw [ENNReal.toReal_ofReal (hnn m hm), smul_eq_mul]
      exact mul_comm _ _
    have hinner : resistanceResponse ((volume.restrict (Ici 0)).withDensity
          (fun m => ENNReal.ofReal (σ m))) (J (t - a)) =
        ∫ m in Ici 0, doseResponse (max (J (t - a) - m) 0) * σ m ∂volume := by
      simp only [resistanceResponse]
      rw [hwd]
      exact hmeas
    change S 0 * resistanceResponse ((volume.restrict (Ici 0)).withDensity
          (fun m => ENNReal.ofReal (σ m))) (J (t - a)) * P a * κ a =
        S 0 * (∫ m in Ici 0, doseResponse (max (J (t - a) - m) 0) * σ m) *
          P a * κ a
    rw [hinner]
  · intro hPk
    have hae : ∀ᵐ a ∂(volume.restrict (Ici 0)), 0 ≤ P a * κ a := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, hκnonneg] with a ham hκ
      exact mul_nonneg (hP a (mem_Ici.mp ham)).1 hκ
    have hInt : Integrable (fun a => P a * κ a) (volume.restrict (Ici 0)) := hPk
    have hlin : (∫⁻ a in Ici 0, ENNReal.ofReal (P a * κ a) ∂volume) =
        ENNReal.ofReal (∫ a in Ici 0, P a * κ a ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hae).symm
    simp only [basicReproductionNumber]
    rw [hlin, ← ENNReal.ofReal_mul hS₀]

end WantedExt.Biology.KermackMcKendrickDoseThresholdWanted
