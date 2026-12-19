/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib

/-!
# Sublinear growth of the running maximum of Brownian motion

Almost surely, for every `ε > 0`, eventually `sup_{u ≤ t} |B u| ≤ ε t`.

Proof by time inversion: `W t = t * B (1 / t)` is a pre-Brownian motion
(`IsPreBrownianReal.inv`). On a countable dense set of times `D`, the paths of `W` and `B`
have the same law (uniqueness of projective limits), so the measurable event "the path is small
near `0` along `D`", which holds a.s. for the continuous process `B`, also holds a.s. for `W`.
Continuity of `W` on `(0, ∞)` (inherited from `B`) and density of `D` then give
`|B s| ≤ ε s` for all large `s`, and continuity of `B` on compacts handles small times.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace Domains.Biology.Ecology.StochasticFoodChain.BrownianGrowth
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/- The path of a process, restricted to a set of times `D`. -/
def pathOn (D : Set ℝ≥0) (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : D → ℝ := fun q ↦ X q ω

lemma aemeasurable_pathOn {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (D : Set ℝ≥0)
    [Countable D] : AEMeasurable (pathOn D X) P :=
  AEMeasurable.of_eval fun q ↦ hX.aemeasurable q

/- Finite-dimensional marginals of a pre-Brownian path on `D`. -/
lemma map_restrict_map_pathOn {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (D : Set ℝ≥0)
    [Countable D] (J : Finset D) :
    (P.map (pathOn D X)).map J.restrict =
      (BrownianReal.projectiveFamily (J.map (Function.Embedding.subtype _))).map
        (fun g (j : J) ↦ g ⟨j.1.1, Finset.mem_map.2 ⟨j.1, j.2, rfl⟩⟩) := by
  set I : Finset ℝ≥0 := J.map (Function.Embedding.subtype _)
  set r : (I → ℝ) → (J → ℝ) := fun g j ↦ g ⟨j.1.1, Finset.mem_map.2 ⟨j.1, j.2, rfl⟩⟩ with hr_def
  have hr : Measurable r := measurable_pi_iff.2 fun j ↦ measurable_pi_apply _
  have hcomp : J.restrict ∘ pathOn D X = r ∘ (fun ω ↦ I.restrict (X · ω)) := rfl
  rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict _).aemeasurable
      (aemeasurable_pathOn hX D), hcomp,
    ← AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (hX.hasLaw I).aemeasurable,
    (hX.hasLaw I).map_eq]

/- Two pre-Brownian processes have the same path law on a countable set of times. -/
lemma map_pathOn_eq [IsProbabilityMeasure P] {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) (hY : IsPreBrownianReal Y P) (D : Set ℝ≥0) [Countable D] :
    P.map (pathOn D X) = P.map (pathOn D Y) := by
  apply IsProjectiveLimit.unique (P := fun J ↦ (P.map (pathOn D Y)).map J.restrict)
  · intro J
    beta_reduce
    rw [map_restrict_map_pathOn hX D J, map_restrict_map_pathOn hY D J]
  · intro J
    rfl

/- Paths which are small near time `0` along `D`. -/
def smallSet (D : Set ℝ≥0) : Set (D → ℝ) :=
  {f | ∀ k : ℕ, ∃ m : ℕ, ∀ q : D, ((q : ℝ≥0) : ℝ) ≤ 1 / ((m : ℝ) + 1) →
    |f q| ≤ 1 / ((k : ℝ) + 1)}

lemma measurableSet_smallSet (D : Set ℝ≥0) [Countable D] : MeasurableSet (smallSet D) := by
  have h : smallSet D = ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q : D,
      ⋂ (_ : ((q : ℝ≥0) : ℝ) ≤ 1 / ((m : ℝ) + 1)),
        {f : D → ℝ | |f q| ≤ 1 / ((k : ℝ) + 1)} := by
    ext f
    simp [smallSet]
  rw [h]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le (by fun_prop) measurable_const

/- A Brownian path is a.s. small near `0` along `D`. -/
lemma ae_pathOn_mem_smallSet {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (D : Set ℝ≥0) :
    ∀ᵐ ω ∂P, pathOn D B ω ∈ smallSet D := by
  filter_upwards [hB.tendsto_nhds_zero] with ω hω
  intro k
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.1 hω (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun q hq ↦ ?_⟩
  have hdist : dist (q : ℝ≥0) 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact hq.trans_lt hm
  have := h hdist
  rw [Real.dist_eq, sub_zero] at this
  exact this.le

/- Deterministic step: smallness of `t ↦ t * B (1 / t)` near `0` along a dense set, plus
continuity, gives `|B s| ≤ s / (k + 1)` for large `s`. -/
lemma eventually_abs_le_of_small {b : ℝ≥0 → ℝ} (hb : Continuous b) {D : Set ℝ≥0}
    (hD : Dense D)
    (hs : ∀ k : ℕ, ∃ m : ℕ, ∀ q : D, ((q : ℝ≥0) : ℝ) ≤ 1 / ((m : ℝ) + 1) →
      |((q : ℝ≥0) : ℝ) * b (1 / (q : ℝ≥0))| ≤ 1 / ((k : ℝ) + 1))
    (k : ℕ) : ∃ T : ℝ≥0, ∀ s : ℝ≥0, T ≤ s → |b s| ≤ 1 / ((k : ℝ) + 1) * s := by
  obtain ⟨m, hm⟩ := hs k
  refine ⟨(m : ℝ≥0) + 2, fun s hsT ↦ ?_⟩
  have hs_pos : (0 : ℝ≥0) < s := lt_of_lt_of_le (by positivity) hsT
  set c : ℝ≥0 := 1 / ((m : ℝ≥0) + 1) with hc_def
  set t : ℝ≥0 := 1 / s with ht_def
  have ht_pos : 0 < t := by positivity
  have ht_lt : t < c := by
    rw [ht_def, hc_def]
    apply one_div_lt_one_div_of_lt (by positivity)
    exact lt_of_lt_of_le (by norm_num) hsT
  set h : ℝ≥0 → ℝ := fun x ↦ |(x : ℝ) * b (1 / x)| with hh_def
  have hcont : ContinuousAt h t := by
    have h1 : ContinuousAt (fun x : ℝ≥0 ↦ 1 / x) t := by
      simp only [one_div]
      exact continuousAt_inv₀ ht_pos.ne'
    have h2 : ContinuousAt (fun x : ℝ≥0 ↦ b (1 / x)) t := hb.continuousAt.comp h1
    exact ((NNReal.continuous_coe.continuousAt).mul h2).abs
  have hmem : t ∈ closure (Ioo 0 c ∩ D) :=
    hD.open_subset_closure_inter isOpen_Ioo ⟨ht_pos, ht_lt⟩
  have hmaps : MapsTo h (Ioo 0 c ∩ D) (Iic (1 / ((k : ℝ) + 1))) := by
    rintro q ⟨⟨-, hqc⟩, hqD⟩
    have hq : (q : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
      have : (q : ℝ) < (c : ℝ) := hqc
      rw [hc_def] at this
      push_cast at this
      exact this.le
    exact hm ⟨q, hqD⟩ hq
  have hht : h t ∈ Iic (1 / ((k : ℝ) + 1)) := by
    have := hcont.continuousWithinAt.mem_closure hmem hmaps
    rwa [closure_Iic] at this
  have hht2 : |((t : ℝ≥0) : ℝ) * b (1 / t)| ≤ 1 / ((k : ℝ) + 1) := hht
  have hs_pos' : (0 : ℝ) < s := hs_pos
  have e1 : ((t : ℝ≥0) : ℝ) = 1 / (s : ℝ) := by rw [ht_def, NNReal.coe_div, NNReal.coe_one]
  have e2 : 1 / t = s := by rw [ht_def, one_div_one_div]
  rw [e1, e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (s : ℝ)), one_div_mul_eq_div,
    div_le_iff₀ hs_pos'] at hht2
  exact hht2

/- Deterministic step: from `|b s| ≤ s/(k+1)` eventually for all `k` and continuity of `b`,
get the running-maximum bound. -/
lemma eventually_sup_le {b : ℝ≥0 → ℝ} (hb : Continuous b)
    (h : ∀ k : ℕ, ∃ T : ℝ≥0, ∀ s : ℝ≥0, T ≤ s → |b s| ≤ 1 / ((k : ℝ) + 1) * s)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ≥0, u ≤ t → |b u| ≤ ε * t := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨T, hT⟩ := h k
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hb.continuousOn
  filter_upwards [eventually_ge_atTop (max T (Real.toNNReal (M / ε)))] with t ht u hu
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have htM : M / ε ≤ (t : ℝ) :=
    Real.toNNReal_le_iff_le_coe.1 (le_trans (le_max_right _ _) ht)
  rcases le_total u T with huT | hTu
  · have := hM u ⟨zero_le, huT⟩
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [div_le_iff₀ hε] at htM
    linarith
  · refine (hT u hTu).trans ?_
    have hu0 : (0 : ℝ) ≤ u := u.2
    have hut : (u : ℝ) ≤ t := hu
    calc 1 / ((k : ℝ) + 1) * u ≤ ε * u := by gcongr
      _ ≤ ε * t := by gcongr

/- Almost surely, the running maximum of `|B|` on `[0, t]` is `o(t)`. -/
theorem IsBrownianReal.ae_eventually_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ≥0, u ≤ t → |B u ω| ≤ ε * t := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  set W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (t : ℝ) * B (1 / t) ω with hW_def
  have hW : IsPreBrownianReal W P := hB.toIsPreBrownianReal.inv
  have hWsmall : ∀ᵐ ω ∂P, pathOn D W ω ∈ smallSet D := by
    have h1 := (ae_map_iff (p := (· ∈ smallSet D)) (aemeasurable_pathOn hB.toIsPreBrownianReal D)
      (measurableSet_smallSet D)).2 (ae_pathOn_mem_smallSet hB D)
    rw [← map_pathOn_eq hW hB.toIsPreBrownianReal D] at h1
    exact (ae_map_iff (p := (· ∈ smallSet D)) (aemeasurable_pathOn hW D)
      (measurableSet_smallSet D)).1 h1
  filter_upwards [hB.cont, hWsmall] with ω hc hs ε hε
  exact eventually_sup_le hc (eventually_abs_le_of_small hc hD hs) hε

/- Almost surely, the running maximum of a finite linear combination of Brownian motions
on `[0, t]` is `o(t)`. -/
theorem ae_eventually_abs_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ l, IsBrownianReal (B l) P) (c : ι → ℝ) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ≥0, u ≤ t →
      |∑ l, c l * B l u ω| ≤ ε * t := by
  have h := ae_all_iff.2 fun l ↦ IsBrownianReal.ae_eventually_abs_le (hB l)
  filter_upwards [h] with ω hω ε hε
  set C : ℝ := ∑ l, |c l| + 1 with hC_def
  have hC0 : 0 ≤ ∑ l, |c l| := Finset.sum_nonneg fun l _ ↦ abs_nonneg (c l)
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ t : ℝ≥0 in atTop, ∀ l, ∀ u : ℝ≥0, u ≤ t → |B l u ω| ≤ ε / C * t :=
    eventually_all.2 fun l ↦ hω l (ε / C) (div_pos hε hC)
  filter_upwards [hev] with t ht u hu
  have ht0 : (0 : ℝ) ≤ t := t.2
  calc |∑ l, c l * B l u ω| ≤ ∑ l, |c l * B l u ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l, |c l| * |B l u ω| := by simp_rw [abs_mul]
    _ ≤ ∑ l, |c l| * (ε / C * t) := by
        gcongr with l _
        exact ht l u hu
    _ = (∑ l, |c l|) * (ε / C * t) := by rw [Finset.sum_mul]
    _ ≤ C * (ε / C * t) := by
        gcongr
        linarith
    _ = ε * t := by field_simp

end Domains.Biology.Ecology.StochasticFoodChain.BrownianGrowth
