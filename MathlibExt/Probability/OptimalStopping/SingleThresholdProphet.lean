/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The single-threshold prophet inequality -/

open MeasureTheory Set

namespace ProbabilityTheory

private def reach {ι Ω : Type*} [LT ι] (X : ι → Ω → ℝ) (A : Set ℝ) (i : ι) : Set Ω :=
  {ω | ∀ j, j < i → X j ω ∉ A}

private def firstAccept {ι Ω : Type*} [LT ι] (X : ι → Ω → ℝ) (A : Set ℝ) (i : ι) : Set Ω :=
  reach X A i ∩ X i ⁻¹' A

private theorem measurableSet_reach {ι Ω : Type*} [LinearOrder ι] [Countable ι]
    [MeasurableSpace Ω] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    {A : Set ℝ} (hA : MeasurableSet A) (i : ι) : MeasurableSet (reach X A i) := by
  have h : reach X A i = ⋂ j : {j : ι // j < i}, (X j ⁻¹' A)ᶜ := by
    ext ω
    simp [reach]
  rw [h]
  exact MeasurableSet.iInter fun j => (hX j hA).compl

private theorem integral_reach_mul {ι Ω : Type*} [LinearOrder ι] [Countable ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {X : ι → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    {A : Set ℝ} (hA : MeasurableSet A) (i : ι) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, (reach X A i).indicator (g ∘ X i) ω ∂μ =
      μ.real (reach X A i) * ∫ ω, g (X i ω) ∂μ := by
  let L : Set ι := {j | j < i}
  let R : Set ι := {i}
  have hdis : Disjoint L R := by
    refine Set.disjoint_left.mpr fun j hj hk => ?_
    have he : j = i := hk
    have hlt : j < i := hj
    rw [he] at hlt
    exact (lt_irrefl i) hlt
  let f : (L → ℝ) → ℝ :=
    (⋂ j : L, (Function.eval j ⁻¹' A)ᶜ).indicator 1
  let k : (R → ℝ) → ℝ := fun z => g (z ⟨i, rfl⟩)
  have hf : Measurable f := measurable_const.indicator
    (MeasurableSet.iInter fun j => ((measurable_pi_apply j) hA).compl)
  have hk : Measurable k := hg.comp (measurable_pi_apply _)
  have hi := (hind.indepFun_set L R hdis hX).comp hf hk
  have hleft : f ∘ (fun ω (j : L) => X j ω) = (reach X A i).indicator (1 : Ω → ℝ) := by
    funext ω
    have he : (fun j : L => X j ω) ∈ ⋂ j : L, (Function.eval j ⁻¹' A)ᶜ ↔
        ω ∈ reach X A i := by simp [L, reach]
    change (⋂ j : L, (Function.eval j ⁻¹' A)ᶜ).indicator (1 : (L → ℝ) → ℝ)
        (fun j : L => X j ω) = (reach X A i).indicator (1 : Ω → ℝ) ω
    by_cases h : ω ∈ reach X A i
    · rw [indicator_of_mem (he.mpr h), indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (fun hh => h (he.mp hh)), indicator_of_notMem h]
  have hright : k ∘ (fun ω (j : R) => X j ω) = g ∘ X i := rfl
  rw [hleft, hright] at hi
  have h := hi.integral_fun_mul_eq_mul_integral
    ((measurable_const.indicator (measurableSet_reach hX hA i)).aestronglyMeasurable)
    ((hg.comp (hX i)).aestronglyMeasurable)
  rw [integral_indicator_one (measurableSet_reach hX hA i)] at h
  change (∫ ω, (reach X A i).indicator (g ∘ X i) ω ∂μ) =
    μ.real (reach X A i) * ∫ ω, (g ∘ X i) ω ∂μ
  rw [← h]
  congr with ω
  by_cases hω : ω ∈ reach X A i <;> simp [hω]

private theorem firstAccept_decomposition {ι Ω : Type*} [LinearOrder ι] [Fintype ι]
    (X : ι → Ω → ℝ) (p : ℝ) (A : Set ℝ) (hlo : Ioi p ⊆ A) (hhi : A ⊆ Ici p)
    (ω : Ω) :
    (∑ i, (firstAccept X A i).indicator (X i) ω) =
      {ω | ∃ i, X i ω ∈ A}.indicator (fun _ => p) ω +
        ∑ i, (reach X A i).indicator (fun ω => max (X i ω - p) 0) ω := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => X i ω ∈ A)
  have ha (i : ι) : i ∈ s ↔ X i ω ∈ A := by simp [s]
  by_cases h : s.Nonempty
  · let j := s.min' h
    have hj : X j ω ∈ A := (ha j).mp (s.min'_mem h)
    have hreach : ω ∈ reach X A j := by
      intro i hi hAi
      exact (not_le_of_gt hi) (s.min'_le i ((ha i).mpr hAi))
    have hstop : ω ∈ firstAccept X A j := ⟨hreach, hj⟩
    have hother : ∀ i, i ≠ j → ω ∉ firstAccept X A i := by
      intro i hne hi
      have hle : j ≤ i := s.min'_le i ((ha i).mpr hi.2)
      exact hi.1 j (lt_of_le_of_ne hle (fun he => hne he.symm)) hj
    have hotherG : ∀ i, i ≠ j →
        (reach X A i).indicator (fun ω => max (X i ω - p) 0) ω = 0 := by
      intro i hne
      by_cases hi : ω ∈ reach X A i
      · have hAi : X i ω ∉ A := fun hAi => hother i hne ⟨hi, hAi⟩
        have hle : X i ω ≤ p := le_of_not_gt fun hgt => hAi (hlo hgt)
        rw [indicator_of_mem hi, max_eq_right (sub_nonpos.mpr hle)]
      · exact indicator_of_notMem hi _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hi =>
      indicator_of_notMem (hother i hi) _), indicator_of_mem hstop,
      Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun i _ hi => hotherG i hi),
      indicator_of_mem hreach, indicator_of_mem (show ∃ i, X i ω ∈ A from ⟨j, hj⟩),
      max_eq_left (sub_nonneg.mpr (hhi hj))]
    ring
  · have hno (i : ι) : X i ω ∉ A := fun hi => h ⟨i, (ha i).mpr hi⟩
    have hleft (i : ι) : (firstAccept X A i).indicator (X i) ω = 0 :=
      indicator_of_notMem (fun hi : ω ∈ firstAccept X A i => hno i hi.2) _
    have hright (i : ι) : (reach X A i).indicator (fun ω => max (X i ω - p) 0) ω = 0 := by
      have hle : X i ω ≤ p := le_of_not_gt fun hgt => hno i (hlo hgt)
      simp [max_eq_right (sub_nonpos.mpr hle)]
    simp [hleft, hright, show ¬∃ i, X i ω ∈ A from fun ⟨i, hi⟩ => hno i hi]

/-- The payoff from accepting the first observation in `A` in the given order of the indices.
The sum has at most one nonzero term, and the payoff is zero if there is no accepted value. -/
@[expose] public noncomputable def singleThresholdReward {ι Ω : Type*}
    [LinearOrder ι] [Fintype ι] (X : ι → Ω → ℝ) (A : Set ℝ) (ω : Ω) : ℝ := by
  classical
  exact ∑ i, {η | X i η ∈ A ∧ ∀ j, j < i → X j η ∉ A}.indicator (X i) ω

private theorem singleThresholdReward_eq_sum {ι Ω : Type*} [LinearOrder ι] [Fintype ι]
    (X : ι → Ω → ℝ) (A : Set ℝ) (ω : Ω) :
    singleThresholdReward X A ω = ∑ i, (firstAccept X A i).indicator (X i) ω := by
  classical
  unfold singleThresholdReward
  congr 1
  funext i
  congr 1
  ext η
  exact and_comm

private theorem measurable_sup'_univ {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) :
    Measurable fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) := by
  apply measurable_of_Iic
  intro t
  have h : (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)) ⁻¹' Iic t =
      ⋂ i, X i ⁻¹' Iic t := by
    ext ω
    simp [Finset.sup'_le_iff]
  rw [h]
  exact MeasurableSet.iInter fun i => hX i measurableSet_Iic

private theorem measurableSet_anyAccept {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {X : ι → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {ω | ∃ i, X i ω ∈ A} := by
  have h : {ω | ∃ i, X i ω ∈ A} = ⋃ i, X i ⁻¹' A := by ext; simp
  rw [h]
  exact MeasurableSet.iUnion fun i => hX i hA

private theorem integrable_threshold_excess {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) (t : ℝ) :
    Integrable (fun ω => max (X ω - t) 0) μ :=
  (hX.sub (integrable_const t)).sup (integrable_const 0)

/-- **Expected maximum bounded by a threshold and the total excess.** For a finite nonempty
family of almost surely nonnegative, measurable, integrable prizes on a probability space, the
expected maximum is at most $t + \beta$ at any real cutoff $t$, where $\beta$ is the sum of the
expectations of $\max(X_i-t,0)$. Independence is not needed. See T. Roughgarden,
[CS364A Lecture 6](https://theory.stanford.edu/~tim/f13/l/l6.pdf), Theorem 2.1, equation (5). -/
public theorem integral_max_le_threshold_add_excess {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω) (t : ℝ) :
    (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ∂μ) ≤
      t + ∑ i, ∫ ω, max (X i ω - t) 0 ∂μ := by
  classical
  let V (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
  let G (i : ι) (ω : Ω) := max (X i ω - t) 0
  have hVi : Integrable V μ := by
    refine (integrable_finsetSum Finset.univ (fun i _ => hint i)).mono_nonneg
      (measurable_sup'_univ hX).aestronglyMeasurable ?_ ?_
    · filter_upwards [hpos] with ω hω
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => X i ω)
      rw [show V ω = X i ω from hi]
      exact hω i
    · filter_upwards [hpos] with ω hω
      exact Finset.sup'_le _ _ fun i hi => Finset.single_le_sum (fun j _ => hω j) hi
  have hGi (i : ι) : Integrable (G i) μ := integrable_threshold_excess (hint i) t
  change (∫ ω, V ω ∂μ) ≤ t + ∑ i, ∫ ω, G i ω ∂μ
  rw [← integral_finsetSum Finset.univ (fun i _ => hGi i)]
  have hle : (∫ ω, V ω - t ∂μ) ≤ ∫ ω, ∑ i, G i ω ∂μ := by
    refine integral_mono (hVi.sub (integrable_const t))
      (integrable_finsetSum Finset.univ (fun i _ => hGi i)) (fun ω => ?_)
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => X i ω)
    change V ω - t ≤ ∑ i, G i ω
    rw [show V ω = X i ω from he]
    exact (le_max_left (X i ω - t) 0).trans
      (Finset.single_le_sum (f := fun j => G j ω) (fun _ _ => le_max_right _ _) hi)
  rw [integral_sub hVi (integrable_const t), integral_const, probReal_univ, one_smul] at hle
  linarith

/-- **Payoff bound at an arbitrary cutoff.** For a finite ordered family of independent,
measurable, integrable prizes on a probability space, accept the first prize in a measurable set
$A$ with $(t,\infty) \subseteq A \subseteq [t,\infty)$, and collect zero if none is accepted.
The expected payoff is at least $tp + (1-p)\beta$, where $p$ is the probability of any acceptance
and $\beta$ is the sum of the expected positive excesses above $t$. The rule reaches each prize
with probability at least $1-p$, independently of that prize. For nonnegative prizes and cutoff,
see the strict-rule tail bound before the union bound in J. Correa et al.,
[Recent Developments in Prophet Inequalities](https://www.sigecom.org/exchanges/volume_17/1/CORREA.pdf),
§2, pp. 63–64, and the non-strict payoff bound in T. Roughgarden,
[CS364A Lecture 6](https://theory.stanford.edu/~tim/f13/l/l6.pdf), equation (4). -/
public theorem single_threshold_reward_cutoff_bound {ι Ω : Type*} [LinearOrder ι] [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ)
    (hind : iIndepFun X μ) (t : ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (hlo : Ioi t ⊆ A) (hhi : A ⊆ Ici t) :
    let p := μ.real {ω | ∃ i, X i ω ∈ A}
    let β := ∑ i, ∫ ω, max (X i ω - t) 0 ∂μ
    t * p + (1 - p) * β ≤ ∫ ω, singleThresholdReward X A ω ∂μ := by
  classical
  intro p β
  let G (i : ι) (ω : Ω) := max (X i ω - t) 0
  let B : Set Ω := {ω | ∃ i, X i ω ∈ A}
  have hBm : MeasurableSet B := measurableSet_anyAccept hX hA
  have hweight (i : ι) : μ.real Bᶜ ≤ μ.real (reach X A i) :=
    measureReal_mono fun ω hω _ _ hj => hω ⟨_, hj⟩
  have hbudget : μ.real Bᶜ * β ≤ ∑ i, μ.real (reach X A i) * ∫ ω, G i ω ∂μ := by
    change μ.real Bᶜ * (∑ i, ∫ ω, G i ω ∂μ) ≤ _
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hweight i)
      (integral_nonneg fun _ => le_max_right _ _)
  have hdecomp : (fun ω => singleThresholdReward X A ω) =
      fun ω => B.indicator (fun _ => t) ω +
        ∑ i, (reach X A i).indicator (G i) ω := by
    funext ω
    rw [singleThresholdReward_eq_sum, firstAccept_decomposition X t A hlo hhi]
  have hsurplus (i : ι) : Integrable ((reach X A i).indicator (G i)) μ :=
    (integrable_threshold_excess (hint i) t).indicator (measurableSet_reach hX hA i)
  have hfactor (i : ι) : ∫ ω, (reach X A i).indicator (G i) ω ∂μ =
      μ.real (reach X A i) * ∫ ω, G i ω ∂μ :=
    integral_reach_mul hX hind hA i
      ((measurable_id.sub measurable_const).max measurable_const)
  change t * μ.real B + (1 - μ.real B) * β ≤ _
  rw [hdecomp, integral_add ((integrable_const t).indicator hBm)
      (integrable_finsetSum Finset.univ (fun i _ => hsurplus i)),
    integral_indicator_const t hBm, smul_eq_mul,
    integral_finsetSum Finset.univ (fun i _ => hsurplus i)]
  simp_rw [hfactor]
  rw [mul_comm t, ← probReal_univ (μ := μ), ← measureReal_compl hBm]
  exact add_le_add (le_refl _) hbudget

/-- **Strict cutoff bound in terms of the expected maximum.** Let $M$ be the maximum of a finite
nonempty ordered family of independent, almost surely nonnegative, measurable, integrable prizes
on a probability space. At any real threshold $t$, accepting the first prize strictly above $t$
and taking zero if there is none gives expected reward at least $t+R(\mathbb{E}[M]-2t)$, where
$R=\Pr[M\le t]$ is the probability of no acceptance. In particular, $t=\mathbb{E}[M]/2$ or
$R=1/2$ yields at least half the expected maximum. For nonnegative $t$, this is the bound in
J. Correa et al., [Recent Developments in Prophet Inequalities](https://www.sigecom.org/exchanges/volume_17/1/CORREA.pdf),
§2, pp. 63–64, written using the probability of no acceptance. -/
public theorem single_threshold_reward_strict_cutoff_bound {ι Ω : Type*} [LinearOrder ι]
    [Fintype ι] [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω)
    (hind : iIndepFun X μ) (t : ℝ) :
    let M (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
    let R := μ.real {ω | M ω ≤ t}
    t + R * ((∫ ω, M ω ∂μ) - 2 * t) ≤ ∫ ω, singleThresholdReward X (Ioi t) ω ∂μ := by
  intro M R
  let B : Set Ω := {ω | ∃ i, X i ω ∈ Ioi t}
  have hno : Bᶜ = {ω | M ω ≤ t} := by
    ext ω
    simp [B, M, Finset.sup'_le_iff, not_lt]
  have hp : 1 - μ.real B = R := by
    change 1 - μ.real B = μ.real {ω | M ω ≤ t}
    rw [← hno, measureReal_compl (measurableSet_anyAccept hX measurableSet_Ioi), probReal_univ]
  have hE : (∫ ω, M ω ∂μ) - t ≤ ∑ i, ∫ ω, max (X i ω - t) 0 ∂μ := by
    linarith [integral_max_le_threshold_add_excess X hX hint hpos t]
  calc
    _ = t * μ.real B + R * ((∫ ω, M ω ∂μ) - t) := by rw [← hp]; ring
    _ ≤ t * μ.real B + R * (∑ i, ∫ ω, max (X i ω - t) 0 ∂μ) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hE
        (show 0 ≤ R from measureReal_nonneg))
    _ ≤ _ := by
      rw [← hp]
      exact single_threshold_reward_cutoff_bound X hX hint hind t (Ioi t)
        measurableSet_Ioi Subset.rfl Ioi_subset_Ici_self

private theorem half_le_threshold_bound {M t β p : ℝ} (hM : M ≤ t + β)
    (h : 0 ≤ (p - 1 / 2) * (t - β)) : M / 2 ≤ t * p + (1 - p) * β := by
  nlinarith

/-- **Median threshold when the total excess is large.** Let $M$ be the maximum of a finite
nonempty ordered family of independent, almost surely nonnegative, measurable, integrable prizes
on a probability space. Suppose $\Pr[M>m]\le 1/2$, as holds at any median $m$ of $M$. If the sum
of the expected positive excesses above $m$ is at least $m$, taking the first prize strictly above
$m$ (and zero if there is none) earns at least half the expected maximum. This deterministic
choice of ties is inspired by [E. Samuel-Cahn (1984)](https://doi.org/10.1214/aop/1176993150);
the present rule uses a zero fallback, not the last observation. -/
public theorem single_threshold_prophet_median_strict {ι Ω : Type*} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω)
    (hind : iIndepFun X μ) (m : ℝ) :
    let M (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
    let β := ∑ i, ∫ ω, max (X i ω - m) 0 ∂μ
    μ.real {ω | m < M ω} ≤ 1 / 2 → m ≤ β →
      (∫ ω, M ω ∂μ) / 2 ≤ ∫ ω, singleThresholdReward X (Ioi m) ω ∂μ := by
  intro M β hmedian hβ
  let B : Set Ω := {ω | ∃ i, X i ω ∈ Ioi m}
  have hB : B = {ω | m < M ω} := by
    ext ω
    simp [B, M, Finset.lt_sup'_iff]
  have hp : μ.real B ≤ 1 / 2 := hB ▸ hmedian
  exact (half_le_threshold_bound (p := μ.real B) (integral_max_le_threshold_add_excess
    X hX hint hpos m) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp)
      (sub_nonpos.mpr hβ))).trans
    (single_threshold_reward_cutoff_bound X hX hint hind m (Ioi m)
      measurableSet_Ioi Subset.rfl Ioi_subset_Ici_self)

/-- **Median threshold when the total excess is small.** Let $M$ be the maximum of a finite
nonempty ordered family of independent, almost surely nonnegative, measurable, integrable prizes
on a probability space. Suppose $\Pr[M<m]\le 1/2$, as holds at any median $m$ of $M$. If the sum
of the expected positive excesses above $m$ is at most $m$, taking the first prize at least $m$
(and zero if there is none) earns at least half the expected maximum. This is the other
deterministic choice of ties inspired by [E. Samuel-Cahn (1984)](https://doi.org/10.1214/aop/1176993150),
with zero rather than the last observation as fallback. -/
public theorem single_threshold_prophet_median_nonstrict {ι Ω : Type*} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω)
    (hind : iIndepFun X μ) (m : ℝ) :
    let M (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
    let β := ∑ i, ∫ ω, max (X i ω - m) 0 ∂μ
    μ.real {ω | M ω < m} ≤ 1 / 2 → β ≤ m →
      (∫ ω, M ω ∂μ) / 2 ≤ ∫ ω, singleThresholdReward X (Ici m) ω ∂μ := by
  intro M β hmedian hβ
  let B : Set Ω := {ω | ∃ i, X i ω ∈ Ici m}
  have hno : Bᶜ = {ω | M ω < m} := by
    ext ω
    simp [B, M, Finset.sup'_lt_iff, not_le]
  have hp : 1 / 2 ≤ μ.real B := by
    have hadd := measureReal_add_measureReal_compl (μ := μ) (measurableSet_anyAccept hX
      (A := Ici m) measurableSet_Ici)
    change μ.real B + μ.real Bᶜ = μ.real univ at hadd
    rw [hno, probReal_univ] at hadd
    linarith
  exact (half_le_threshold_bound (p := μ.real B) (integral_max_le_threshold_add_excess
    X hX hint hpos m) (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hβ))).trans
    (single_threshold_reward_cutoff_bound X hX hint hind m (Ici m)
      measurableSet_Ici Ioi_subset_Ici_self Subset.rfl)

/-- **Prophet inequality with a single threshold.** For independent, nonnegative, integrable
observations, set `p` to one half of the expected maximum. The expected payoff from accepting
the first observation in `A` is at least `p` whenever `A` is measurable and lies between
`(p, ∞)` and `[p, ∞)`. In particular, the same bound holds for both decisions on a tie.
See B. Lucier, *An economic view of prophet inequalities*, Theorem 3.1. -/
public theorem single_threshold_prophet_inequality {ι Ω : Type*} [LinearOrder ι] [Fintype ι]
    [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hpos : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ X i ω)
    (hind : iIndepFun X μ) :
    let p := (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ∂μ) / 2
    ∀ A : Set ℝ, MeasurableSet A → Ioi p ⊆ A → A ⊆ Ici p →
      p ≤ ∫ ω, singleThresholdReward X A ω ∂μ := by
  intro p A hA hlo hhi
  let q := μ.real {ω | ∃ i, X i ω ∈ A}
  let β := ∑ i, ∫ ω, max (X i ω - p) 0 ∂μ
  have hβ : p ≤ β := by
    let M (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω)
    have hE : (∫ ω, M ω ∂μ) ≤ p + β := integral_max_le_threshold_add_excess X hX hint hpos p
    have hp : p = (∫ ω, M ω ∂μ) / 2 := rfl
    linarith
  have hq : 0 ≤ 1 - q := by
    rw [← probReal_univ (μ := μ), ← measureReal_compl (measurableSet_anyAccept hX hA)]
    exact measureReal_nonneg
  calc
    p = p * q + (1 - q) * p := by ring
    _ ≤ p * q + (1 - q) * β := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hβ hq)
    _ ≤ _ := single_threshold_reward_cutoff_bound X hX hint hind p A hA hlo hhi

/-- **The factor one half is sharp in the prophet inequality.** The first prize is one.
The second is zero except with probability `ε`, when it is `1/ε`. The expected maximum is
`2 - ε`. A first decision `d₁` depends only on the first prize, and a second decision `d₂`
may see both prizes. Every such policy has expected payoff at most one. See the two-chest
example in B. Lucier, *An economic view of prophet inequalities*, §2. -/
public theorem single_threshold_prophet_two_prize_sharpness (ε : Set.Icc (0 : ℝ) 1)
    (hε : 0 < (ε : ℝ)) :
    let μ := bernoulliMeasure ((ε : ℝ)⁻¹) 0 ε
    (∫ x, max (1 : ℝ) x ∂μ) = 2 - (ε : ℝ) ∧
    ∀ (d₁ : ℝ → Bool) (d₂ : ℝ → ℝ → Bool),
      (∫ x, if d₁ 1 then (1 : ℝ) else if d₂ 1 x then x else 0 ∂μ) ≤ 1 := by
  intro μ
  have hεinv : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hε, one_mul]
    exact ε.2.2
  have hmul : (ε : ℝ) * (ε : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  constructor
  · rw [show μ = bernoulliMeasure ((ε : ℝ)⁻¹) 0 ε from rfl, integral_bernoulliMeasure]
    simp only [smul_eq_mul, max_eq_right hεinv, max_eq_left (zero_le_one : (0 : ℝ) ≤ 1), hmul,
      mul_one]
    ring
  · intro d₁ d₂
    rw [show μ = bernoulliMeasure ((ε : ℝ)⁻¹) 0 ε from rfl, integral_bernoulliMeasure]
    cases d₁ 1
    · cases d₂ 1 ((ε : ℝ)⁻¹)
      · simp
      · simp [smul_eq_mul, hmul]
    · simp [smul_eq_mul]

end ProbabilityTheory
