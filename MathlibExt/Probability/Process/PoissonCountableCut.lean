/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BlumenthalZeroOne
public import MathlibExt.Probability.Process.CountableCutLaw
public import MathlibExt.Probability.Process.PoissonPathSplit
public import MathlibExt.Probability.Process.StabilizingEventLaw
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Instances.Discrete
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Poisson increments after a countably valued cut -/

@[expose] public section

open MeasureTheory Set Filter
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration)
open scoped NNReal ENNReal MeasureTheory Topology

namespace ProbabilityTheory.IsPoissonProcess

-- The natural filtration of the real-valued cast of the count process.
@[nolint docBlame] def observedPast {Ω : Type*} [m : MeasurableSpace Ω]
    {N : ℝ≥0 → Ω → ℕ} (hm : ∀ t, Measurable (N t)) : Filtration ℝ≥0 m :=
  naturalFiltration (fun u ω ↦ (N u ω : ℝ))
    (fun u ↦ (measurable_of_countable _).comp (hm u))

lemma measure_inter_shifted_increment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonProcess N r P) (hm : ∀ t, Measurable (N t))
    (s t : ℝ≥0) {B : Set Ω} (hB : MeasurableSet[observedPast hm s] B)
    {A : Set ℕ} (hA : MeasurableSet A) :
    P (B ∩ (fun ω ↦ N (s + t) ω - N s ω) ⁻¹' A) = P B * poissonMeasure (r * t) A := by
  let C (ω : Ω) : ℕ := N (s + t) ω - N s ω
  let past (ω : Ω) (u : ℝ≥0) := N (min s u) ω
  have hPast : observedPast hm s ≤ MeasurableSpace.comap past inferInstance := by
    change (⨆ (u : ℝ≥0) (_ : u ≤ s),
      MeasurableSpace.comap (fun ω ↦ (N u ω : ℝ)) inferInstance) ≤ _
    apply iSup₂_le
    intro u hu
    let read (w : ℝ≥0 → ℕ) : ℝ := w u
    have hread : Measurable read :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_pi_apply u)
    have he : (fun ω ↦ (N u ω : ℝ)) = read ∘ past := by
      funext ω
      simp only [Function.comp_apply, read, past, min_eq_right hu]
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hread.comap_le
  have hpaths := (hN.indep_before_after hm s).comp measurable_id (measurable_pi_apply t)
  change Indep (MeasurableSpace.comap past inferInstance)
    (MeasurableSpace.comap C inferInstance) P at hpaths
  have hind := indep_of_indep_of_le_left hpaths hPast
  have hA' : MeasurableSet[MeasurableSpace.comap C inferInstance] (C ⁻¹' A) :=
    hA.preimage (Measurable.of_comap_le le_rfl)
  have h := (hind.indepSet_of_measurableSet hB hA').measure_inter_eq_mul
  have hl : HasLaw C (poissonMeasure (r * t)) P := by
    have hs := (hN.shift s).hasLaw_sub (s := 0) (t := t) zero_le
    simpa only [add_zero, Nat.sub_self, Nat.sub_zero, tsub_zero, C] using hs
  have hC : P (C ⁻¹' A) = poissonMeasure (r * t) A := hl.measure_eq (p := (· ∈ A)) hA
  change P (B ∩ C ⁻¹' A) = P B * poissonMeasure (r * t) A
  rw [h, hC]

-- Poisson increments after a countably valued cut. Let a countable-valued selector choose a
-- deterministic cut of a Poisson process, and let $B$ be an event whose slice at each cut belongs
-- to the observed past at that cut. Then the count in the next $t$ units of time factors on $B$
-- with Poisson mean $rt$. The slices of $B$ must be measurable at their respective cuts; this is
-- the stopped-past condition used here.
--
-- Source: derived here from deterministic independence of future increments and countable
-- additivity over the cut values.
theorem measure_inter_countable_cut_increment {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonProcess N r P) (hm : ∀ t, Measurable (N t))
    (cut : Ω → J) (s : J → ℝ≥0) (t : ℝ≥0)
    (hcut : ∀ i, MeasurableSet {ω | cut ω = i})
    {B : Set Ω} (hB : MeasurableSet B)
    (hBcut : ∀ i, MeasurableSet[observedPast hm (s i)] (B ∩ {ω | cut ω = i}))
    {A : Set ℕ} (hA : MeasurableSet A) :
    P (B ∩ (fun ω ↦ N (s (cut ω) + t) ω - N (s (cut ω)) ω) ⁻¹' A) =
      P B * poissonMeasure (r * t) A := by
  let V (i : J) (ω : Ω) := N (s i + t) ω - N (s i) ω
  exact measure_select_countable_factor cut V hcut (fun i ↦ (hm _).sub (hm _)) hB
    (fun i _ hA' ↦ hN.measure_inter_shifted_increment hm (s i) t (hBcut i) hA') hA

-- Poisson increments at a right-approximated cut. Suppose a time $\tau$ is approached from above
-- by countably valued cuts, and the slices of $B$ are measurable at each approximating cut. For
-- an almost surely right-continuous Poisson process, the increment of length $t$ after $\tau$
-- factors on $B$ with mean $rt$.
--
-- Source: derived here from countable-cut factorization and right continuity of the counts.
theorem measure_inter_increment_of_right_cut_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonProcess N r P) (hm : ∀ t, Measurable (N t))
    (hR : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N t ω))
    (τ : Ω → ℝ≥0) (cut : ℕ → Ω → ℕ) (s : ℕ → ℕ → ℝ≥0) (t : ℝ≥0)
    (hcut : ∀ n i, MeasurableSet {ω | cut n ω = i})
    {B : Set Ω} (hB : MeasurableSet B)
    (hBc : ∀ n i, MeasurableSet[observedPast hm (s n i)] (B ∩ {ω | cut n ω = i}))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ s n (cut n ω)) atTop (𝓝 (τ ω)) ∧
      ∀ᶠ n in atTop, τ ω ≤ s n (cut n ω))
    {A : Set ℕ} (hA : MeasurableSet A) :
    P (B ∩ (fun ω ↦ N (τ ω + t) ω - N (τ ω) ω) ⁻¹' A) = P B * poissonMeasure (r * t) A := by
  let V (n i : ℕ) (ω : Ω) := N (s n i + t) ω - N (s n i) ω
  let E (n : ℕ) := B ∩ (fun ω ↦ V n (cut n ω) ω) ⁻¹' A
  have hE (n : ℕ) : MeasurableSet (E n) := by
    change MeasurableSet (B ∩ (fun ω ↦ V n (cut n ω) ω) ⁻¹' A)
    rw [select_preimage_inter]
    exact MeasurableSet.iUnion fun i ↦ (hB.inter (hcut n i)).inter ((hm _).sub (hm _) hA)
  apply measure_eq_const_of_ae_eventually_mem_iff hE
    (fun n ↦ hN.measure_inter_countable_cut_increment hm (cut n) (s n) t (hcut n) hB
      (hBc n) hA)
  filter_upwards [hlim, hR] with ω hw hRω
  have hc (a : ℝ≥0) : Tendsto (fun n ↦ N (s n (cut n ω) + a) ω) atTop (𝓝 (N (τ ω + a) ω)) := by
    have h₁ : Tendsto (fun n ↦ s n (cut n ω) + a) atTop (𝓝 (τ ω + a)) :=
      hw.1.add tendsto_const_nhds
    have h₂ : ∀ᶠ n in atTop, s n (cut n ω) + a ∈ Ici (τ ω + a) :=
      hw.2.mono fun n hn ↦ add_le_add_left hn a
    have h₃ : Tendsto (fun u ↦ N u ω) (𝓝[Ici (τ ω + a)] (τ ω + a))
        (𝓝 (N (τ ω + a) ω)) :=
      (isRightContinuous_iff_continuousWithinAt_Ici.mp hRω) (τ ω + a)
    exact h₃.comp (tendsto_nhdsWithin_iff.mpr ⟨h₁, h₂⟩)
  have he (a : ℝ≥0) : ∀ᶠ n in atTop, N (s n (cut n ω) + a) ω = N (τ ω + a) ω :=
    (hc a).eventually (mem_nhds_discrete.mpr (mem_singleton _))
  filter_upwards [he 0, he t] with n h₀ ht
  simp only [add_zero] at h₀
  change (ω ∈ B ∧ N (s n (cut n ω) + t) ω - N (s n (cut n ω)) ω ∈ A) ↔
    (ω ∈ B ∧ N (τ ω + t) ω - N (τ ω) ω ∈ A)
  rw [h₀, ht]

-- Round the clock upward to a dyadic grid.
@[nolint docBlame] noncomputable def upperIndex (n : ℕ) (x : ℝ≥0) : ℕ := ⌈x * (2 : ℝ≥0) ^ n⌉₊
@[nolint docBlame] noncomputable def gridTime (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (2 : ℝ≥0) ^ n

lemma upperIndex_le_iff (n i : ℕ) (x : ℝ≥0) : upperIndex n x ≤ i ↔ x ≤ gridTime n i := by
  unfold upperIndex gridTime
  rw [Nat.ceil_le, le_div_iff₀ (by positivity)]

lemma measurable_upperIndex (n : ℕ) : Measurable (upperIndex n) := by
  apply measurable_of_Iic
  intro j
  have h : upperIndex n ⁻¹' Iic j = Iic (gridTime n j) :=
    Set.ext fun t ↦ upperIndex_le_iff n j t
  rw [h]
  exact measurableSet_Iic

lemma tendsto_gridTime_upperIndex (x : ℝ≥0) :
    Tendsto (fun n ↦ gridTime n (upperIndex n x)) atTop (𝓝 x) := by
  have hp : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ≥0) / 2) (by norm_num) (by norm_num))
  have hu : Tendsto (fun n : ℕ ↦ x + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 x) := by
    simpa only [add_zero] using tendsto_const_nhds.add hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ (upperIndex_le_iff n (upperIndex n x) x).mp le_rfl) ?_
  intro n
  have hpos : 0 < (2 : ℝ≥0) ^ n := by positivity
  apply (div_le_iff₀ hpos).mpr
  rw [add_mul, div_mul_cancel₀ _ hpos.ne']
  exact (Nat.ceil_lt_add_one (zero_le : 0 ≤ x * (2 : ℝ≥0) ^ n)).le

/-- **A Poisson increment after one stopping time.** Let $N$ be a Poisson process of rate
$r\geq 0$ with measurable evaluations and almost surely right-continuous paths. Let $\tau$ take
finite nonnegative values and let $B$ be measurable. For each deterministic $s\geq 0$ assume
that both $\{\tau\leq s\}$ and $B\cap\{\tau\leq s\}$ are measurable in the sigma-algebra
generated by $N(v)$ for $0\leq v\leq s$. For $t\geq 0$ and $A\subseteq\mathbb N$, one has
$P(B\cap\{N(\tau+t)-N(\tau)\in A\})=P(B)\operatorname{Pois}(rt)(A)$, using truncated
subtraction on natural-valued counts.

Source: derived here by rounding the cut upwards on a dyadic grid and using right continuity. -/
theorem measure_inter_increment_at_stopping_cut {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (hN : IsPoissonProcess N r P) (hm : ∀ t, Measurable (N t))
    (hR : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ N t ω)) (τ : Ω → ℝ≥0) (t : ℝ≥0)
    (hτ : ∀ s, MeasurableSet[observedPast hm s] {ω | τ ω ≤ s})
    {B : Set Ω} (hB : MeasurableSet B)
    (hBτ : ∀ s, MeasurableSet[observedPast hm s] (B ∩ {ω | τ ω ≤ s}))
    {A : Set ℕ} (hA : MeasurableSet A) :
    P (B ∩ (fun ω ↦ N (τ ω + t) ω - N (τ ω) ω) ⁻¹' A) = P B * poissonMeasure (r * t) A := by
  let cut (n : ℕ) (ω : Ω) := upperIndex n (τ ω)
  have hlevel (n i : ℕ) : {ω | cut n ω ≤ i} = {ω | τ ω ≤ gridTime n i} :=
    Set.ext fun ω ↦ upperIndex_le_iff n i (τ ω)
  have hslice (U : Set Ω) (hU : ∀ s, MeasurableSet[observedPast hm s] (U ∩ {ω | τ ω ≤ s}))
      (n i : ℕ) : MeasurableSet[observedPast hm (gridTime n i)] (U ∩ {ω | cut n ω = i}) := by
    have he : U ∩ {ω | cut n ω = i} =
        (U ∩ {ω | cut n ω ≤ i}) \ ⋃ j : Fin i, U ∩ {ω | cut n ω ≤ j.val} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff, mem_iUnion]
      constructor
      · rintro ⟨hU', hi⟩
        refine ⟨⟨hU', hi.le⟩, ?_⟩
        rintro ⟨j, _, hj⟩
        exact j.isLt.not_ge (hi ▸ hj)
      · rintro ⟨⟨hU', hle⟩, hout⟩
        refine ⟨hU', le_antisymm hle ?_⟩
        by_contra! hlt
        exact hout ⟨⟨cut n ω, hlt⟩, hU', le_rfl⟩
    rw [he]
    simp_rw [hlevel]
    refine (hU _).diff (MeasurableSet.iUnion fun j ↦ ?_)
    have hg : gridTime n (j : ℕ) ≤ gridTime n i := by
      unfold gridTime
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) zero_le
    exact (MeasurableSpace.le_def.mp ((observedPast hm).mono hg)) _ (hU _)
  have hcut (n i : ℕ) : MeasurableSet {ω | cut n ω = i} := by
    have hu := hslice univ (fun s ↦ by simpa only [univ_inter] using hτ s) n i
    have hmeas : MeasurableSet[observedPast hm (gridTime n i)] {ω | cut n ω = i} := by
      simpa only [univ_inter] using hu
    exact (MeasurableSpace.le_def.mp ((observedPast hm).le (gridTime n i))) _ hmeas
  exact hN.measure_inter_increment_of_right_cut_approx hm hR τ cut gridTime t hcut hB
    (hslice B hBτ) (Eventually.of_forall fun ω ↦ ⟨tendsto_gridTime_upperIndex (τ ω),
      Eventually.of_forall fun n ↦ (upperIndex_le_iff n _ _).mp le_rfl⟩) hA

end ProbabilityTheory.IsPoissonProcess
