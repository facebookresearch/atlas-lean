/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.UniversalCloneSize
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


/-!
# Large-time clone size moments

Moment identities and the six regimes of the clone size mean and variance for general
wild-type growth.

## Main results

* `WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted.cloneMoments_regimes` gives
  the three regimes for each of the mean and variance.

## References

* M. D. Nicholson, T. Antal, *Universal asymptotic clone size distribution for general population
  growth*, Bull. Math. Biol. 78 (2016) 2243–2276, <https://doi.org/10.1007/s11538-016-0221-x>;
  numbering from arXiv:1604.04936v2: Definition 1, Theorem 2, Corollaries 1 and 3, and
  Appendix D.
-/

@[expose] public section

open Real Filter Topology Asymptotics
open Domains.Biology.CancerGenomics.UniversalCloneSize

namespace WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted

private lemma birthDeath_secondMoment {β t : ℝ} (hβ : β < 1)
    (ht : 0 ≤ t) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 *
      MathlibExt.Probability.LinearBirthDeath.prob 1 β t k)
      ((2 * exp (2 * (1 - β) * t) - (1 + β) * exp ((1 - β) * t)) / (1 - β)) := by
  have hne : (1 : ℝ) ≠ β := ne_of_gt hβ
  have hE : 1 ≤ exp ((1 - β) * t) := one_le_exp (mul_nonneg (by linarith) ht)
  have hD : 0 < exp ((1 - β) * t) - β := by linarith
  have hr0 : 0 ≤ MathlibExt.Probability.LinearBirthDeath.geomRatio 1 β t := by
    simp only [MathlibExt.Probability.LinearBirthDeath.geomRatio, hne, ↓reduceIte, one_mul]
    exact div_nonneg (by linarith) hD.le
  have hr1 : MathlibExt.Probability.LinearBirthDeath.geomRatio 1 β t < 1 := by
    have h := MathlibExt.Probability.LinearBirthDeath.one_sub_geomRatio_of_ne
      zero_le_one ht hne
    simp only [one_mul] at h
    have : 0 < (1 - β) / (exp ((1 - β) * t) - β) := div_pos (by linarith) hD
    linarith
  have hr : ‖MathlibExt.Probability.LinearBirthDeath.geomRatio 1 β t‖ < 1 := by
    rwa [Real.norm_of_nonneg hr0]
  have hs := ((hasSum_sq_mul_geometric_of_norm_lt_one hr).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 2)).add
      (hasSum_geometric_of_norm_lt_one hr)
  have hs' := hs.mul_left ((1 - MathlibExt.Probability.LinearBirthDeath.extinctionProb 1 β t) *
    (1 - MathlibExt.Probability.LinearBirthDeath.geomRatio 1 β t))
  refine (hasSum_nat_add_iff' 1).1 ?_
  convert hs' using 1
  · funext k
    simp only [Nat.cast_add, Nat.cast_one, MathlibExt.Probability.LinearBirthDeath.prob]
    ring
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero]
    rw [MathlibExt.Probability.LinearBirthDeath.one_sub_extinctionProb_of_ne zero_le_one ht hne,
      MathlibExt.Probability.LinearBirthDeath.one_sub_geomRatio_of_ne zero_le_one ht hne]
    simp only [MathlibExt.Probability.LinearBirthDeath.geomRatio, hne, ↓reduceIte, one_mul]
    rw [show 2 * (1 - β) * t = (1 - β) * t + (1 - β) * t by ring, exp_add]
    have hlam : 1 - β ≠ 0 := by linarith
    field_simp
    ring

private lemma cloneMoment_integral {n : ℝ → ℝ} {β t : ℝ} (hn : IsGrowthFunction n)
    (hβ0 : 0 ≤ β) (ht : 0 < t) (p : ℕ) (G : ℝ → ℝ)
    (hGc : ContinuousOn G (Set.Ici 0))
    (hG : ∀ x, 0 ≤ x → HasSum (fun k : ℕ => (k : ℝ) ^ p *
      MathlibExt.Probability.LinearBirthDeath.prob 1 β x k) (G x)) :
    HasSum (fun k : ℕ => (k : ℝ) ^ p * clonePmf n β t k)
      ((cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * G (t - τ)) := by
  have hi : HasSum (fun k : ℕ => ∫ τ in (0 : ℝ)..t,
      n τ * ((k : ℝ) ^ p * MathlibExt.Probability.LinearBirthDeath.prob 1 β (t - τ) k))
      (∫ τ in (0 : ℝ)..t, n τ * G (t - τ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k τ => n t * ((k : ℝ) ^ p *
        MathlibExt.Probability.LinearBirthDeath.prob 1 β (t - τ) k)) ?_ ?_ ?_ ?_ ?_
    · intro k
      rw [Set.uIoc_of_le ht.le]
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (hn.continuousOn.mono Set.Ioc_subset_Ioi_self).mul ?_
      refine continuousOn_const.mul ?_
      intro τ hτ
      have hc : ContinuousAt
          (fun x => MathlibExt.Probability.LinearBirthDeath.prob 1 β x k) (t - τ) := by
        cases k with
        | zero => exact (MathlibExt.Probability.LinearBirthDeath.hasDerivAt_prob_zero
            zero_le_one hβ0 (by linarith [hτ.2])).continuousAt
        | succ k => exact (MathlibExt.Probability.LinearBirthDeath.hasDerivAt_prob_succ
            zero_le_one hβ0 (by linarith [hτ.2]) k).continuousAt
      exact (hc.comp (by fun_prop : ContinuousAt (fun τ : ℝ => t - τ) τ)).continuousWithinAt
    · intro k
      refine Eventually.of_forall fun τ hτ => ?_
      rw [Set.uIoc_of_le ht.le] at hτ
      have hnτ := (hn.pos τ hτ.1).le
      have hp := MathlibExt.Probability.LinearBirthDeath.prob_nonneg
        zero_le_one hβ0 (by linarith [hτ.2] : 0 ≤ t - τ) k
      rw [norm_mul, Real.norm_of_nonneg hnτ,
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) hp)]
      exact mul_le_mul_of_nonneg_right
        (hn.monotoneOn hτ.1 ht hτ.2) (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) hp)
    · refine Eventually.of_forall fun τ hτ => ?_
      rw [Set.uIoc_of_le ht.le] at hτ
      exact ((hG (t - τ) (by linarith [hτ.2])).mul_left (n t)).summable
    · have hc : ContinuousOn (fun τ => n t * G (t - τ)) (Set.Icc 0 t) :=
        continuousOn_const.mul (hGc.comp (by fun_prop) fun τ hτ => by
          exact sub_nonneg.mpr hτ.2)
      refine hc.intervalIntegrable_of_Icc ht.le |>.congr ?_
      rw [Set.uIoc_of_le ht.le]
      intro τ hτ
      dsimp only
      rw [tsum_mul_left, (hG (t - τ) (by linarith [hτ.2])).tsum_eq]
    · refine Eventually.of_forall fun τ hτ => ?_
      rw [Set.uIoc_of_le ht.le] at hτ
      exact (hG (t - τ) (by linarith [hτ.2])).mul_left (n τ)
  convert hi.mul_left (cloneMass n t)⁻¹ using 1
  funext k
  simp only [clonePmf]
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  exact intervalIntegral.integral_congr fun τ _ => by ring

private lemma cloneMean_integral {n : ℝ → ℝ} {β t : ℝ} (hn : IsGrowthFunction n)
    (hβ0 : 0 ≤ β) (ht : 0 < t) :
    (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) =
      (cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * exp ((1 - β) * (t - τ)) := by
  simpa using (cloneMoment_integral hn hβ0 ht 1
    (fun x => exp ((1 - β) * x)) (by fun_prop) fun x hx => by
      simpa using MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob
        zero_le_one hβ0 hx).tsum_eq

private lemma cloneSecondMoment_integral {n : ℝ → ℝ} {β t : ℝ} (hn : IsGrowthFunction n)
    (hβ0 : 0 ≤ β) (hβ : β < 1) (ht : 0 < t) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k) =
      (cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ *
        ((2 * exp (2 * (1 - β) * (t - τ)) - (1 + β) * exp ((1 - β) * (t - τ))) /
          (1 - β)) := by
  exact (cloneMoment_integral hn hβ0 ht 2
    (fun x => (2 * exp (2 * (1 - β) * x) - (1 + β) * exp ((1 - β) * x)) / (1 - β))
    (by fun_prop) fun x hx => birthDeath_secondMoment hβ hx).tsum_eq

private lemma quotient_eventually_lt {f g f' g' : ℝ → ℝ} {L b : ℝ}
    (hff : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hgg : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
    (hgp : ∀ᶠ t in atTop, 0 < g' t) (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun t => f' t / g' t) atTop (𝓝 L)) (hb : L < b) :
    ∀ᶠ t in atTop, f t / g t < b := by
  let c := (L + b) / 2
  have hLc : L < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hff.and (hgg.and (hgp.and (hd.eventually (gt_mem_nhds hLc)))))
  have hh : ∀ x, T ≤ x → HasDerivAt (fun t => f t - c * g t) (f' x - c * g' x) x := by
    intro x hx
    exact (hT x hx).1.sub ((hT x hx).2.1.const_mul c)
  have hm : AntitoneOn (fun t => f t - c * g t) (Set.Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => f' x - c * g' x) (convex_Ici T)
      (fun x hx => (hh x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      exact (hh x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have h := hT x (interior_subset hx)
      have hi := (div_lt_iff₀ h.2.2.1).1 h.2.2.2
      linarith
  have hK : Tendsto (fun t => (f T - c * g T) / g t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  filter_upwards [eventually_ge_atTop T, hg.eventually_gt_atTop 0,
    hK.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with t ht hgt hKt
  have hmt := hm (le_rfl : T ∈ Set.Ici T) ht ht
  have hle : f t / g t ≤ c + (f T - c * g T) / g t := by
    rw [div_le_iff₀ hgt]
    have heq := div_mul_cancel₀ (f T - c * g T) hgt.ne'
    nlinarith
  exact hle.trans_lt (by linarith)

private lemma quotient_tendsto {f g f' g' : ℝ → ℝ} {L : ℝ}
    (hff : ∀ᶠ t in atTop, HasDerivAt f (f' t) t)
    (hgg : ∀ᶠ t in atTop, HasDerivAt g (g' t) t)
    (hgp : ∀ᶠ t in atTop, 0 < g' t) (hg : Tendsto g atTop atTop)
    (hd : Tendsto (fun t => f' t / g' t) atTop (𝓝 L)) :
    Tendsto (fun t => f t / g t) atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨?_, fun b hb => quotient_eventually_lt hff hgg hgp hg hd hb⟩
  intro a ha
  have hneg := quotient_eventually_lt (hff.mono fun t ht => ht.neg) hgg hgp hg
    (by simpa only [neg_div] using hd.neg) (neg_lt_neg ha)
  simpa only [Pi.neg_apply, neg_div, neg_lt_neg_iff] using hneg

private lemma growth_mul_exp_atTop {n : ℝ → ℝ} {δ a : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (ha : a < δ) :
    Tendsto (fun t => n t * exp (-a * t)) atTop atTop := by
  have hc : 0 < (δ - a) / 2 := by linarith
  have he := tendsto_exp_atTop.comp
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop hc)
  apply tendsto_atTop_mono' atTop ?_ he
  filter_upwards [eventually_gt_atTop 0,
    hδ.eventually (lt_mem_nhds (show (δ + a) / 2 < δ by linarith))] with t ht hnt
  have hl := (lt_div_iff₀ ht).1 hnt
  rw [show -a * t = -(a * t) by ring, exp_neg, ← div_eq_mul_inv,
    ← exp_log (hn.pos t ht), ← exp_sub]
  apply exp_le_exp.mpr
  change (δ - a) / 2 * t ≤ log (n t) - a * t
  nlinarith

private lemma weightedMass_hasDeriv {n : ℝ → ℝ} (hn : IsGrowthFunction n)
    (a t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, n τ * exp (-a * τ))
      (n t * exp (-a * t)) t := by
  have hc : ContinuousOn (fun τ => n τ * exp (-a * τ)) (Set.Ioi 0) :=
    hn.continuousOn.mul (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hn.intervalIntegrable ht.le).mul_continuousOn (by fun_prop))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc t ht) (hc.continuousAt (Ioi_mem_nhds ht))

private lemma cloneMass_hasDeriv {n : ℝ → ℝ} (hn : IsGrowthFunction n) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (cloneMass n) (n t) t := by
  exact intervalIntegral.integral_hasDerivAt_right (hn.intervalIntegrable ht.le)
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hn.continuousOn t ht)
    (hn.continuousOn.continuousAt (Ioi_mem_nhds ht))

private lemma weightedMass_ratio_limit {n : ℝ → ℝ} {δ a : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (ha0 : 0 ≤ a) (ha : a < δ) :
    Tendsto (fun t => (∫ τ in (0 : ℝ)..t, n τ * exp (-a * τ)) /
      (exp (-a * t) * cloneMass n t)) atTop (𝓝 (δ / (δ - a))) := by
  have hδp : 0 < δ := lt_of_le_of_lt ha0 ha
  have hA := tendsto_cloneMass_div hn hδ hδp
  have hlim : Tendsto (fun t => 1 - a * (cloneMass n t / n t)) atTop
      (𝓝 (1 - a * δ⁻¹)) := tendsto_const_nhds.sub (hA.const_mul a)
  have hpos : 0 < 1 - a * δ⁻¹ := by
    rw [← div_eq_mul_inv, sub_pos, div_lt_one hδp]
    exact ha
  have hgp : ∀ᶠ t in atTop, 0 < exp (-a * t) * (n t - a * cloneMass n t) := by
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (lt_mem_nhds hpos)] with t ht hp
    apply mul_pos (exp_pos _) _
    have hnt := hn.pos t ht
    have heq : (1 - a * (cloneMass n t / n t)) * n t = n t - a * cloneMass n t := by
      field_simp
    rw [← heq]
    exact mul_pos hp hnt
  have hd : Tendsto (fun t => n t * exp (-a * t) /
      (exp (-a * t) * (n t - a * cloneMass n t))) atTop (𝓝 (δ / (δ - a))) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).div hlim hpos.ne'
    have heq : 1 / (1 - a * δ⁻¹) = δ / (δ - a) := by field_simp
    rw [heq] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hgp] with t ht hp
    change 1 / (1 - a * (cloneMass n t / n t)) =
      n t * exp (-a * t) / (exp (-a * t) * (n t - a * cloneMass n t))
    have hnt := (hn.pos t ht).ne'
    have hexp := (exp_pos (-a * t)).ne'
    have hden := (pos_of_mul_pos_right hp (exp_pos _).le).ne'
    field_simp
  have hg : Tendsto (fun t => exp (-a * t) * cloneMass n t) atTop atTop := by
    have hm := (growth_mul_exp_atTop hn hδ ha).const_mul_atTop
      (show 0 < δ⁻¹ / 2 by positivity)
    apply tendsto_atTop_mono' atTop ?_ hm
    filter_upwards [eventually_gt_atTop 0,
      hA.eventually (lt_mem_nhds (show δ⁻¹ / 2 < δ⁻¹ by linarith [inv_pos.mpr hδp]))] with t ht hAt
    have hnt := hn.pos t ht
    have hi := (lt_div_iff₀ hnt).1 hAt
    change δ⁻¹ / 2 * (n t * exp (-a * t)) ≤ exp (-a * t) * cloneMass n t
    nlinarith [exp_pos (-a * t)]
  refine quotient_tendsto ?_ ?_ hgp hg hd
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact weightedMass_hasDeriv hn a t ht
  · filter_upwards [eventually_gt_atTop 0] with t ht
    convert (((hasDerivAt_id t).const_mul (-a)).exp.mul (cloneMass_hasDeriv hn ht)) using 1
    · funext s
      rfl
    · simp only [id_eq]
      ring

private lemma exponentialMoment_limit {n : ℝ → ℝ} {δ a : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (ha0 : 0 ≤ a) (ha : a < δ) :
    Tendsto (fun t => (cloneMass n t)⁻¹ *
      ∫ τ in (0 : ℝ)..t, n τ * exp (a * (t - τ))) atTop (𝓝 (δ / (δ - a))) := by
  refine (weightedMass_ratio_limit hn hδ ha0 ha).congr' ?_
  filter_upwards with t
  rw [show (fun τ => n τ * exp (a * (t - τ))) =
      fun τ => exp (a * t) * (n τ * exp (-a * τ)) by
        funext τ
        rw [show a * (t - τ) = a * t + -a * τ by ring, exp_add]
        ring, intervalIntegral.integral_const_mul]
  rw [show -a * t = -(a * t) by ring, exp_neg]
  field_simp

private lemma cloneSecondMoment_eq {n : ℝ → ℝ} {β t : ℝ} (hn : IsGrowthFunction n)
    (hβ0 : 0 ≤ β) (hβ : β < 1) (ht : 0 < t) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k) =
      (2 / (1 - β)) * ((cloneMass n t)⁻¹ *
        ∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))) -
      ((1 + β) / (1 - β)) * ((cloneMass n t)⁻¹ *
        ∫ τ in (0 : ℝ)..t, n τ * exp ((1 - β) * (t - τ))) := by
  have h1 := (hn.intervalIntegrable ht.le).mul_continuousOn
    (by fun_prop : ContinuousOn (fun τ => exp ((1 - β) * (t - τ))) (Set.uIcc 0 t))
  have h2 := (hn.intervalIntegrable ht.le).mul_continuousOn
    (by fun_prop : ContinuousOn (fun τ => exp (2 * (1 - β) * (t - τ))) (Set.uIcc 0 t))
  rw [cloneSecondMoment_integral hn hβ0 hβ ht]
  have heq : (fun τ => n τ *
      ((2 * exp (2 * (1 - β) * (t - τ)) - (1 + β) * exp ((1 - β) * (t - τ))) /
        (1 - β))) = fun τ => (2 / (1 - β)) * (n τ * exp (2 * (1 - β) * (t - τ))) -
          ((1 + β) / (1 - β)) * (n τ * exp ((1 - β) * (t - τ))) := by
    funext τ
    ring
  rw [heq, intervalIntegral.integral_sub (h2.const_mul _) (h1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma growthExponent_nonneg {n : ℝ → ℝ} {δ : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) : 0 ≤ δ := by
  obtain ⟨d, hd, h⟩ := hn.exists_tendsto_log_div
  exact (tendsto_nhds_unique h hδ) ▸ hd

private lemma weightedMass_monotone {n : ℝ → ℝ} (hn : IsGrowthFunction n) (a : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ τ in (0 : ℝ)..s, n τ * exp (-a * τ)) ≤
      ∫ τ in (0 : ℝ)..t, n τ * exp (-a * τ) := by
  refine intervalIntegral.integral_mono_interval le_rfl hs hst ?_
    ((hn.intervalIntegrable (hs.trans hst)).mul_continuousOn (by fun_prop))
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact mul_nonneg (hn.pos τ hτ.1).le (exp_pos _).le

private lemma log_of_tendsto_pos {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun t => log (f t) / t) atTop (𝓝 0) :=
  (hf.log hc.ne').div_atTop tendsto_id

private lemma log_cloneMass {n : ℝ → ℝ} {δ : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) :
    Tendsto (fun t => log (cloneMass n t) / t) atTop (𝓝 δ) := by
  rcases (growthExponent_nonneg hn hδ).eq_or_lt with h | h
  · have hzero : δ = 0 := h.symm
    subst δ
    have hlo : Tendsto (fun t : ℝ => log (cloneMass n 1) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hhi : Tendsto (fun t => (log t + log (n t)) / t) atTop (𝓝 0) := by
      simpa only [add_div, zero_add, id_eq] using
        isLittleO_log_id_atTop.tendsto_div_nhds_zero.add hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have hm := weightedMass_monotone hn 0 zero_le_one ht
      simp only [neg_zero, zero_mul, exp_zero, mul_one] at hm
      exact div_le_div_of_nonneg_right (log_le_log (hn.cloneMass_pos one_pos) hm)
        (by linarith)
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have hm : cloneMass n t ≤ t * n t := by
        have hi := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
          (hn.intervalIntegrable ht.le) (intervalIntegrable_const (c := n t))
          (fun τ hτ => hn.monotoneOn hτ.1 ht hτ.2.le)
        simpa [cloneMass] using hi
      have hl := log_le_log (hn.cloneMass_pos ht) hm
      rw [log_mul ht.ne' (hn.pos t ht).ne'] at hl
      exact div_le_div_of_nonneg_right hl ht.le
  · have hA := tendsto_cloneMass_div hn hδ h
    have hl := log_of_tendsto_pos hA (inv_pos.mpr h)
    have hh := hδ.add hl
    simp only [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [log_div (hn.cloneMass_pos ht).ne' (hn.pos t ht).ne']
    ring

private lemma growth_exp_bound {n : ℝ → ℝ} {δ b : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hb : δ < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → n t ≤ C * exp (b * t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hb))
  let S := max T 1
  let C := max (n S) 1
  have hC : 1 ≤ C := le_max_right _ _
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb0 : 0 ≤ b := (growthExponent_nonneg hn hδ).trans hb.le
  refine ⟨C, by linarith, fun t ht => ?_⟩
  rcases le_or_gt S t with hst | hst
  · have hl := (div_lt_iff₀ ht).1 (hT t ((le_max_left _ _).trans hst))
    have he : n t ≤ exp (b * t) := by
      rw [← exp_log (hn.pos t ht)]
      exact exp_le_exp.mpr hl.le
    exact he.trans (le_mul_of_one_le_left (exp_pos _).le hC)
  · have hnS : n t ≤ n S := hn.monotoneOn ht hS hst.le
    exact (hnS.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right (by linarith) (one_le_exp (mul_nonneg hb0 ht.le)))

private lemma weightedMass_pos {n : ℝ → ℝ} (hn : IsGrowthFunction n) (a : ℝ)
    {t : ℝ} (ht : 0 < t) : 0 < ∫ τ in (0 : ℝ)..t, n τ * exp (-a * τ) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hn.intervalIntegrable ht.le).mul_continuousOn (by fun_prop))
    (fun τ hτ => mul_pos (hn.pos τ hτ.1) (exp_pos _)) ht

private lemma log_weightedMass {n : ℝ → ℝ} {δ a : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (ha : δ ≤ a) :
    Tendsto (fun t => log (∫ τ in (0 : ℝ)..t, n τ * exp (-a * τ)) / t)
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    have hlo : Tendsto (fun t : ℝ =>
        log (∫ τ in (0 : ℝ)..1, n τ * exp (-a * τ)) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [eventually_ge_atTop 1, hlo.eventually (lt_mem_nhds hl)] with t ht hlt
    have hle := log_le_log (weightedMass_pos hn a one_pos)
      (weightedMass_monotone hn a zero_le_one ht)
    exact hlt.trans_le (div_le_div_of_nonneg_right hle (by linarith))
  · intro b hb
    obtain ⟨C, hC, hbound⟩ := growth_exp_bound hn hδ (by linarith : δ < a + b / 2)
    have hhi : Tendsto (fun t : ℝ => log (C * t * exp (b / 2 * t)) / t)
        atTop (𝓝 (b / 2)) := by
      have hc : Tendsto (fun t : ℝ => log C / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hlogt := isLittleO_log_id_atTop.tendsto_div_nhds_zero
      have hh := (hc.add hlogt).add_const (b / 2)
      simp only [zero_add] at hh
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [log_mul (mul_pos hC ht).ne' (exp_pos _).ne', log_mul hC.ne' ht.ne', log_exp]
      change log C / t + log t / t + b / 2 = (log C + log t + b / 2 * t) / t
      field_simp
    filter_upwards [eventually_gt_atTop 0,
      hhi.eventually (gt_mem_nhds (show b / 2 < b by linarith))] with t ht hhit
    have hle : (∫ τ in (0 : ℝ)..t, n τ * exp (-a * τ)) ≤ C * t * exp (b / 2 * t) := by
      have hi := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
        ((hn.intervalIntegrable ht.le).mul_continuousOn
          (by fun_prop : ContinuousOn (fun τ => exp (-a * τ)) (Set.uIcc 0 t)))
        (intervalIntegrable_const (c := C * exp (b / 2 * t))) ?_
      · simpa [mul_assoc, mul_left_comm, mul_comm] using hi
      intro τ hτ
      calc n τ * exp (-a * τ) ≤ C * exp ((a + b / 2) * τ) * exp (-a * τ) :=
          mul_le_mul_of_nonneg_right (hbound τ hτ.1) (exp_pos _).le
        _ = C * exp (b / 2 * τ) := by
          rw [mul_assoc, ← exp_add]
          congr 2
          ring
        _ ≤ C * exp (b / 2 * t) := mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le (by linarith))) hC.le
    exact (div_le_div_of_nonneg_right
      (log_le_log (weightedMass_pos hn a ht) hle) ht.le).trans_lt hhit

private lemma exponentialMoment_factor (n : ℝ → ℝ) (a t : ℝ) :
    (cloneMass n t)⁻¹ * (∫ τ in (0 : ℝ)..t, n τ * exp (a * (t - τ))) =
      exp (a * t) * (∫ τ in (0 : ℝ)..t, n τ * exp (-a * τ)) / cloneMass n t := by
  rw [show (fun τ => n τ * exp (a * (t - τ))) =
      fun τ => exp (a * t) * (n τ * exp (-a * τ)) by
        funext τ
        rw [show a * (t - τ) = a * t + -a * τ by ring, exp_add]
        ring, intervalIntegral.integral_const_mul]
  ring

private lemma exponentialMoment_pos {n : ℝ → ℝ} (hn : IsGrowthFunction n) (a : ℝ)
    {t : ℝ} (ht : 0 < t) :
    0 < (cloneMass n t)⁻¹ * (∫ τ in (0 : ℝ)..t, n τ * exp (a * (t - τ))) := by
  rw [exponentialMoment_factor]
  exact div_pos (mul_pos (exp_pos _) (weightedMass_pos hn a ht)) (hn.cloneMass_pos ht)

private lemma log_exponentialMoment {n : ℝ → ℝ} {δ a : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (ha : δ ≤ a) :
    Tendsto (fun t => log ((cloneMass n t)⁻¹ *
      ∫ τ in (0 : ℝ)..t, n τ * exp (a * (t - τ))) / t) atTop (𝓝 (a - δ)) := by
  have hl := ((log_weightedMass hn hδ ha).sub (log_cloneMass hn hδ)).const_add a
  rw [show a + (0 - δ) = a - δ by ring] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [exponentialMoment_factor, log_div
    (mul_pos (exp_pos _) (weightedMass_pos hn a ht)).ne' (hn.cloneMass_pos ht).ne',
    log_mul (exp_pos _).ne' (weightedMass_pos hn a ht).ne', log_exp]
  field_simp
  ring

private lemma cloneMean_pos {n : ℝ → ℝ} {β t : ℝ} (hn : IsGrowthFunction n)
    (hβ0 : 0 ≤ β) (ht : 0 < t) :
    0 < ∑' k : ℕ, (k : ℝ) * clonePmf n β t k := by
  rw [cloneMean_integral hn hβ0 ht]
  exact exponentialMoment_pos hn (1 - β) ht

private lemma log_cloneMean {n : ℝ → ℝ} {δ β : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hβ0 : 0 ≤ β)
    (ha : δ ≤ 1 - β) :
    Tendsto (fun t => log (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) / t)
      atTop (𝓝 (1 - β - δ)) := by
  refine (log_exponentialMoment hn hδ ha).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [cloneMean_integral hn hβ0 ht]

private lemma critical_truncated_limit {n : ℝ → ℝ} {δ R : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hδ0 : 0 ≤ δ) (hR : 0 < R) :
    Tendsto (fun t => ∫ x in (0 : ℝ)..R, n (t - x) / n t * exp (δ * x))
      atTop (𝓝 R) := by
  have hi : (∫ x in (0 : ℝ)..R, (1 : ℝ)) = R := by simp
  suffices Tendsto (fun t => ∫ x in (0 : ℝ)..R, n (t - x) / n t * exp (δ * x))
      atTop (𝓝 (∫ x in (0 : ℝ)..R, (1 : ℝ))) by simpa only [hi] using this
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := fun t x => n (t - x) / n t * exp (δ * x)) (f := fun _ => (1 : ℝ))
    (l := (atTop : Filter ℝ)) (μ := MeasureTheory.volume)
    (fun _ => exp (δ * R)) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [eventually_gt_atTop R] with t ht
    rw [Set.uIoc_of_le hR.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ((hn.continuousOn.comp (by fun_prop) ?_).div_const (n t)).mul (by fun_prop)
    intro x hx
    exact sub_pos.mpr (hx.2.trans_lt ht)
  · filter_upwards [eventually_gt_atTop R] with t ht
    refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hR.le] at hx
    have hp := hn.pos (t - x) (by linarith [hx.2])
    have hnt := hn.pos t (by linarith)
    have hle : n (t - x) / n t ≤ 1 := (div_le_one hnt).mpr
      (hn.monotoneOn (Set.mem_Ioi.mpr (by linarith [hx.2]))
        (Set.mem_Ioi.mpr (hR.trans ht)) (by linarith [hx.1]))
    rw [Real.norm_of_nonneg (mul_nonneg (div_pos hp hnt).le (exp_pos _).le)]
    exact (mul_le_of_le_one_left (exp_pos _).le hle).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hδ0))
  · refine Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le hR.le] at hx
    have hl := (hn.tendsto_ratio hδ hx.1.le).mul_const (exp (δ * x))
    have heq : exp (-δ * x) * exp (δ * x) = 1 := by rw [← exp_add]; simp
    rwa [heq] at hl

private lemma exponentialMoment_critical_atTop {n : ℝ → ℝ} {δ : ℝ}
    (hn : IsGrowthFunction n) (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ))
    (hδp : 0 < δ) : Tendsto (fun t => (cloneMass n t)⁻¹ *
      ∫ τ in (0 : ℝ)..t, n τ * exp (δ * (t - τ))) atTop atTop := by
  have hA := (tendsto_cloneMass_div hn hδ hδp).inv₀ (inv_ne_zero hδp.ne')
  simp only [inv_div, inv_inv] at hA
  refine tendsto_atTop.2 fun b => ?_
  let R := max 1 (b / δ) + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_left (1 : ℝ) (b / δ)]
  have hRb : b < δ * R := by
    have hle := le_max_right (1 : ℝ) (b / δ)
    have heq := div_mul_cancel₀ b hδp.ne'
    dsimp [R]
    nlinarith
  have hl := hA.mul (critical_truncated_limit hn hδ hδp.le hR)
  filter_upwards [eventually_gt_atTop R, hl.eventually (lt_mem_nhds hRb)] with t ht hlt
  have ht0 : 0 < t := hR.trans ht
  have hI : IntervalIntegrable (fun x => n (t - x) / n t * exp (δ * x))
      MeasureTheory.volume 0 t := by
    have hi := (hn.intervalIntegrable ht0.le).comp_sub_left t
    simp only [sub_self, sub_zero] at hi
    exact (hi.symm.div_const (n t)).mul_continuousOn
      (by fun_prop : ContinuousOn (fun x => exp (δ * x)) (Set.uIcc 0 t))
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 t)]
      (fun x => n (t - x) / n t * exp (δ * x)) := by
    change ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioc 0 t),
      0 ≤ n (t - x) / n t * exp (δ * x)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [show ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ t from by
      simp [MeasureTheory.ae_iff]] with x hxt hx
    have htx : 0 < t - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hxt)
    exact mul_nonneg (div_pos (hn.pos _ htx) (hn.pos t ht0)).le (exp_pos _).le
  have hle := intervalIntegral.integral_mono_interval le_rfl hR.le ht.le hnonneg hI
  have hscale := mul_le_mul_of_nonneg_left hle
    (div_pos (hn.pos t ht0) (hn.cloneMass_pos ht0)).le
  have heq : (n t / cloneMass n t) *
      (∫ x in (0 : ℝ)..t, n (t - x) / n t * exp (δ * x)) =
        (cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * exp (δ * (t - τ)) := by
    have hi := intervalIntegral.integral_comp_sub_left
      (fun x => n (t - x) / n t * exp (δ * x)) (a := 0) (b := t) t
    simp only [sub_sub_cancel, sub_self, sub_zero] at hi
    rw [← hi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    funext τ
    have hnt := (hn.pos t ht0).ne'
    field_simp
  rw [heq] at hscale
  exact (hlt.trans_le hscale).le

private lemma variance_ratio {n : ℝ → ℝ} {β : ℝ} (hn : IsGrowthFunction n)
    (hβ0 : 0 ≤ β) (hβ : β < 1)
    (h1 : Tendsto (fun t => (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) /
      ((cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))))
        atTop (𝓝 0))
    (h2 : Tendsto (fun t => (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2 /
      ((cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))))
        atTop (𝓝 0)) :
    Tendsto (fun t => (∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
      (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2) /
        ((cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))))
      atTop (𝓝 (2 / (1 - β))) := by
  have hh := ((tendsto_const_nhds (x := 2 / (1 - β))).sub
    (h1.const_mul ((1 + β) / (1 - β)))).sub h2
  simp only [mul_zero, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [cloneSecondMoment_eq hn hβ0 hβ ht, ← cloneMean_integral hn hβ0 ht]
  have hq := (exponentialMoment_pos hn (2 * (1 - β)) ht).ne'
  generalize (cloneMass n t)⁻¹ *
    (∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))) = Q at hq ⊢
  generalize (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) = M
  have hlam : 1 - β ≠ 0 := by linarith
  field_simp

private lemma log_mul_from_ratio {f g : ℝ → ℝ} {c d : ℝ}
    (hfg : Tendsto (fun t => f t / g t) atTop (𝓝 c)) (hc : 0 < c)
    (hg : ∀ᶠ t in atTop, 0 < g t)
    (hlog : Tendsto (fun t => log (g t) / t) atTop (𝓝 d)) :
    Tendsto (fun t => log (f t) / t) atTop (𝓝 d) := by
  have hh := hlog.add (log_of_tendsto_pos hfg hc)
  simp only [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hg, hfg.eventually (lt_mem_nhds hc)] with t hgt hft
  have hfp : 0 < f t := by
    have h := mul_pos hft hgt
    rwa [div_mul_cancel₀ _ hgt.ne'] at h
  rw [log_div hfp.ne' hgt.ne']
  ring

private lemma tendsto_zero_of_log_neg {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ t in atTop, 0 < f t)
    (hl : Tendsto (fun t => log (f t) / t) atTop (𝓝 L)) (hL : L < 0) :
    Tendsto f atTop (𝓝 0) := by
  have he := tendsto_exp_atBot.comp
    ((tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop_of_neg
      (show L / 2 < 0 by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (hf.mono fun t ht => ht.le) ?_
  filter_upwards [hf, eventually_gt_atTop 0,
    hl.eventually (gt_mem_nhds (show L < L / 2 by linarith))] with t hft ht hlt
  have hlt' := (div_lt_iff₀ ht).mp hlt
  change f t ≤ exp (L / 2 * t)
  rw [← exp_log hft]
  exact exp_le_exp.mpr hlt'.le

private lemma log_cloneMean_max {n : ℝ → ℝ} {δ β : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun t => log (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) / t)
      atTop (𝓝 (max (1 - β - δ) 0)) := by
  rcases lt_or_ge (1 - β) δ with h | h
  · rw [max_eq_right (by linarith : 1 - β - δ ≤ 0)]
    have hm := exponentialMoment_limit hn hδ (by linarith : 0 ≤ 1 - β) h
    have hp : 0 < δ / (δ - (1 - β)) := div_pos (by linarith) (by linarith)
    refine (log_of_tendsto_pos hm hp).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [cloneMean_integral hn hβ0 ht]
  · rw [max_eq_left (by linarith : 0 ≤ 1 - β - δ)]
    exact log_cloneMean hn hδ hβ0 h

private lemma log_ratio {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ t in atTop, 0 < f t) (hg : ∀ᶠ t in atTop, 0 < g t)
    (hlf : Tendsto (fun t => log (f t) / t) atTop (𝓝 a))
    (hlg : Tendsto (fun t => log (g t) / t) atTop (𝓝 b)) :
    Tendsto (fun t => log (f t / g t) / t) atTop (𝓝 (a - b)) := by
  refine (hlf.sub hlg).congr' ?_
  filter_upwards [hf, hg] with t hft hgt
  rw [log_div hft.ne' hgt.ne', sub_div]

private lemma log_square {f : ℝ → ℝ} {a : ℝ}
    (hlf : Tendsto (fun t => log (f t) / t) atTop (𝓝 a)) :
    Tendsto (fun t => log (f t ^ 2) / t) atTop (𝓝 (2 * a)) := by
  convert hlf.const_mul 2 using 1
  funext t
  rw [log_pow]
  push_cast
  ring

private lemma cloneMass_atTop {n : ℝ → ℝ} (hn : IsGrowthFunction n) :
    Tendsto (cloneMass n) atTop atTop := by
  have ht := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop
    (half_pos (hn.pos 1 one_pos))
  apply tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop 2] with t ht2
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 t)] n := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact (hn.pos τ hτ.1).le
  have hinterval := intervalIntegral.integral_mono_interval zero_le_one ht1 le_rfl
    hnonneg (hn.intervalIntegrable ht0)
  have hi := intervalIntegral.integral_mono_on ht1
    (intervalIntegrable_const (c := n 1)) ((hn.intervalIntegrable ht0).mono_set ?_)
    (fun τ hτ => hn.monotoneOn one_pos (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos hτ.1)) hτ.1)
  · have hh := hi.trans hinterval
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
    change n 1 / 2 * t ≤ cloneMass n t
    change (t - 1) * n 1 ≤ cloneMass n t at hh
    nlinarith [hn.pos 1 one_pos]
  rw [Set.uIcc_of_le ht1, Set.uIcc_of_le ht0]
  exact Set.Icc_subset_Icc zero_le_one le_rfl

private lemma weightedMass_bounded {n : ℝ → ℝ} {a : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 0)) (ha : 0 < a) :
    ∃ K : ℝ, 0 < K ∧ ∀ t, 0 < t →
      (∫ τ in (0 : ℝ)..t, n τ * exp (-a * τ)) ≤ K := by
  obtain ⟨C, hC, hbound⟩ := growth_exp_bound hn hδ (half_pos ha)
  refine ⟨C / (a / 2), div_pos hC (half_pos ha), fun t ht => ?_⟩
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo ht.le
    ((hn.intervalIntegrable ht.le).mul_continuousOn
      (by fun_prop : ContinuousOn (fun τ => exp (-a * τ)) (Set.uIcc 0 t)))
    ((by fun_prop : Continuous (fun τ => C * exp (-(a / 2) * τ))).intervalIntegrable 0 t) ?_
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr (half_pos ha).ne'),
      integral_exp] at hi
    simp only [smul_eq_mul, mul_zero, exp_zero] at hi
    refine hi.trans ?_
    have he := (exp_pos (-(a / 2) * t)).le
    have hhalf := half_pos ha
    rw [show (-(a / 2))⁻¹ = -(a / 2)⁻¹ by simp]
    calc C * (-(a / 2)⁻¹ * (exp (-(a / 2) * t) - 1)) =
          C * (1 - exp (-(a / 2) * t)) / (a / 2) := by ring
      _ ≤ C / (a / 2) := div_le_div_of_nonneg_right (by nlinarith) hhalf.le
  intro τ hτ
  calc n τ * exp (-a * τ) ≤ C * exp (a / 2 * τ) * exp (-a * τ) :=
      mul_le_mul_of_nonneg_right (hbound τ hτ.1) (exp_pos _).le
    _ = C * exp (-(a / 2) * τ) := by
      rw [mul_assoc, ← exp_add]
      congr 2
      ring

private lemma meanSquare_ratio_zero_growth {n : ℝ → ℝ} {β : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 0)) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    Tendsto (fun t => (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2 /
      ((cloneMass n t)⁻¹ * ∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))))
        atTop (𝓝 0) := by
  have hlam : 0 < 1 - β := by linarith
  obtain ⟨K, hK, hbound⟩ := weightedMass_bounded hn hδ hlam
  let B := ∫ τ in (0 : ℝ)..1, n τ * exp (-(2 * (1 - β)) * τ)
  have hB : 0 < B := weightedMass_pos hn _ one_pos
  have hupper : Tendsto (fun t => (K ^ 2 / B) / cloneMass n t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (cloneMass_atTop hn)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_nonneg (sq_nonneg _) (exponentialMoment_pos hn _ ht).le
  · filter_upwards [eventually_ge_atTop 1] with t ht1
    have ht : 0 < t := lt_of_lt_of_le one_pos ht1
    rw [cloneMean_integral hn hβ0 ht, exponentialMoment_factor, exponentialMoment_factor]
    have hA := hn.cloneMass_pos ht
    have h2 := weightedMass_pos hn (2 * (1 - β)) ht
    have h1 := weightedMass_pos hn (1 - β) ht
    have hmono := weightedMass_monotone hn (2 * (1 - β)) zero_le_one ht1
    have hsmall := hbound t ht
    have heq : exp (2 * (1 - β) * t) = exp ((1 - β) * t) ^ 2 := by
      rw [show 2 * (1 - β) * t = (1 - β) * t + (1 - β) * t by ring, exp_add, pow_two]
    rw [heq]
    have hexp := (exp_pos ((1 - β) * t)).ne'
    have heq' : (exp ((1 - β) * t) *
        (∫ τ in (0 : ℝ)..t, n τ * exp (-(1 - β) * τ)) / cloneMass n t) ^ 2 /
        (exp ((1 - β) * t) ^ 2 *
          (∫ τ in (0 : ℝ)..t, n τ * exp (-(2 * (1 - β)) * τ)) / cloneMass n t) =
        (∫ τ in (0 : ℝ)..t, n τ * exp (-(1 - β) * τ)) ^ 2 /
          (cloneMass n t * ∫ τ in (0 : ℝ)..t, n τ * exp (-(2 * (1 - β)) * τ)) := by
      field_simp
    rw [heq']
    calc (∫ τ in (0 : ℝ)..t, n τ * exp (-(1 - β) * τ)) ^ 2 /
          (cloneMass n t * ∫ τ in (0 : ℝ)..t, n τ * exp (-(2 * (1 - β)) * τ))
        ≤ K ^ 2 / (cloneMass n t * ∫ τ in (0 : ℝ)..t, n τ * exp (-(2 * (1 - β)) * τ)) :=
          div_le_div_of_nonneg_right (by nlinarith) (mul_pos hA h2).le
      _ ≤ K ^ 2 / (cloneMass n t * B) := div_le_div_of_nonneg_left (sq_nonneg K)
          (mul_pos hA hB) (mul_le_mul_of_nonneg_left hmono hA.le)
      _ = (K ^ 2 / B) / cloneMass n t := by ring

private lemma exists_subexponential_factor {f : ℝ → ℝ} {a : ℝ}
    (hf : ∀ᶠ t in atTop, 0 < f t)
    (hl : Tendsto (fun t => log (f t) / t) atTop (𝓝 a)) :
    ∃ s : ℝ → ℝ, Tendsto (fun t => log (s t) / t) atTop (𝓝 0) ∧
      f ~[atTop] fun t => exp (a * t) * s t := by
  refine ⟨fun t => f t * exp (-a * t), ?_, ?_⟩
  · have hh := hl.sub_const a
    rw [sub_self] at hh
    refine hh.congr' ?_
    filter_upwards [hf, eventually_gt_atTop 0] with t hft ht
    rw [log_mul hft.ne' (exp_pos _).ne', log_exp]
    field_simp
    ring
  · have heq : (fun t => exp (a * t) * (f t * exp (-a * t))) = f := by
      funext t
      rw [mul_left_comm, ← exp_add, show a * t + -a * t = 0 by ring, exp_zero, mul_one]
    rw [heq]

/-- **Three regimes of the clone size mean and variance.** Let `n` be a general growth function
with growth exponent `δ = lim_{t → ∞} log n_t / t`, let the death rate satisfy `0 ≤ β < 1`, and
write `λ = 1 - β`, `m_t = E[Y_t] = ∑_k k P(Y_t = k)` and `v_t = ∑_k k² P(Y_t = k) - m_t²` for the
mean and variance of the clone size law `P(Y_t = k) = clonePmf n β t k`. Call `f`
subexponential when `log f(t) / t → 0` as `t → ∞`. Then, as `t → ∞`:

* if `λ < δ`, `m_t → δ / (δ - λ)`;
* if `δ = λ`, `m_t ∼ s₁(t)` for a subexponential `s₁` with `s₁(t) → ∞`;
* if `δ < λ`, `m_t ∼ e^{(λ - δ) t} s₂(t)` for a subexponential `s₂`;
* if `2 λ < δ`, `v_t → (δ / λ) (2 / (δ - 2 λ) - (2 - λ) / (δ - λ)) - (δ / (δ - λ))²`;
* if `δ = 2 λ`, `v_t ∼ s₃(t)` for a subexponential `s₃` with `s₃(t) → ∞`;
* if `δ < 2 λ`, `v_t ∼ e^{(2 λ - δ) t} s₄(t)` for a subexponential `s₄`.

Source: M. D. Nicholson, T. Antal, Bull. Math. Biol. 78 (2016) 2243–2276, arXiv:1604.04936v2,
Theorem 2 and Definition 1. -/
public theorem cloneMoments_regimes {n : ℝ → ℝ} {β δ : ℝ} (hn : IsGrowthFunction n)
    (hδ : Tendsto (fun t => log (n t) / t) atTop (𝓝 δ)) (hβ0 : 0 ≤ β) (hβ : β < 1) :
    (1 - β < δ → Tendsto (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k) atTop
        (𝓝 (δ / (δ - (1 - β))))) ∧
      (δ = 1 - β → ∃ s₁ : ℝ → ℝ, Tendsto (fun t => log (s₁ t) / t) atTop (𝓝 0) ∧
        Tendsto s₁ atTop atTop ∧
        (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ~[atTop] s₁) ∧
      (δ < 1 - β → ∃ s₂ : ℝ → ℝ, Tendsto (fun t => log (s₂ t) / t) atTop (𝓝 0) ∧
        (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ~[atTop]
          fun t => exp ((1 - β - δ) * t) * s₂ t) ∧
      (2 * (1 - β) < δ → Tendsto (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
          (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2) atTop
        (𝓝 (δ / (1 - β) * (2 / (δ - 2 * (1 - β)) - (2 - (1 - β)) / (δ - (1 - β))) -
          (δ / (δ - (1 - β))) ^ 2))) ∧
      (δ = 2 * (1 - β) → ∃ s₃ : ℝ → ℝ, Tendsto (fun t => log (s₃ t) / t) atTop (𝓝 0) ∧
        Tendsto s₃ atTop atTop ∧
        (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
          (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2) ~[atTop] s₃) ∧
      (δ < 2 * (1 - β) → ∃ s₄ : ℝ → ℝ, Tendsto (fun t => log (s₄ t) / t) atTop (𝓝 0) ∧
        (fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
          (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2) ~[atTop]
          fun t => exp ((2 * (1 - β) - δ) * t) * s₄ t)
    := by
  have hm : 1 - β < δ → Tendsto
      (fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k) atTop
      (𝓝 (δ / (δ - (1 - β)))) := by
    intro h
    refine (exponentialMoment_limit hn hδ (by linarith) h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (cloneMean_integral hn hβ0 ht).symm
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    refine ⟨(fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k), ?_, ?_, IsEquivalent.refl⟩
    · simpa only [h, sub_self] using log_cloneMean hn hδ hβ0 h.le
    · have hl := exponentialMoment_critical_atTop hn hδ (by linarith : 0 < δ)
      refine hl.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [cloneMean_integral hn hβ0 ht, h]
  · intro h
    refine exists_subexponential_factor ?_ (log_cloneMean hn hδ hβ0 h.le)
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact cloneMean_pos hn hβ0 ht
  · intro h
    have hlam : 0 < 1 - β := by linarith
    have h1 := exponentialMoment_limit hn hδ hlam.le (by linarith : 1 - β < δ)
    have h2 := exponentialMoment_limit hn hδ (by linarith : 0 ≤ 2 * (1 - β)) h
    have hv := ((h2.const_mul (2 / (1 - β))).sub
      (h1.const_mul ((1 + β) / (1 - β)))).sub ((hm (by linarith)).pow 2)
    have heq : (2 / (1 - β)) * (δ / (δ - 2 * (1 - β))) -
        ((1 + β) / (1 - β)) * (δ / (δ - (1 - β))) - (δ / (δ - (1 - β))) ^ 2 =
        δ / (1 - β) * (2 / (δ - 2 * (1 - β)) -
          (2 - (1 - β)) / (δ - (1 - β))) - (δ / (δ - (1 - β))) ^ 2 := by ring
    rw [heq] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [cloneSecondMoment_eq hn hβ0 hβ ht]
  · intro h
    let q : ℝ → ℝ := fun t => (cloneMass n t)⁻¹ *
      ∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))
    let v : ℝ → ℝ := fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k -
      (∑' k : ℕ, (k : ℝ) * clonePmf n β t k) ^ 2
    have hq : Tendsto q atTop atTop := by
      simpa only [q, ← h] using exponentialMoment_critical_atTop hn hδ (by linarith : 0 < δ)
    have hmean := hm (by linarith : 1 - β < δ)
    have hvq : Tendsto (fun t => v t / q t) atTop (𝓝 (2 / (1 - β))) :=
      variance_ratio hn hβ0 hβ (hmean.div_atTop hq) ((hmean.pow 2).div_atTop hq)
    have hcp : 0 < 2 / (1 - β) := div_pos two_pos (by linarith)
    have hlogq : Tendsto (fun t => log (q t) / t) atTop (𝓝 0) := by
      simpa only [q, ← h, sub_self] using log_exponentialMoment hn hδ h.le
    refine ⟨v, log_mul_from_ratio hvq hcp ?_ hlogq, ?_, IsEquivalent.refl⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact exponentialMoment_pos hn (2 * (1 - β)) ht
    · have hh := hvq.pos_mul_atTop hcp hq
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact div_mul_cancel₀ _ (exponentialMoment_pos hn (2 * (1 - β)) ht).ne'
  · intro h
    let m : ℝ → ℝ := fun t => ∑' k : ℕ, (k : ℝ) * clonePmf n β t k
    let q : ℝ → ℝ := fun t => (cloneMass n t)⁻¹ *
      ∫ τ in (0 : ℝ)..t, n τ * exp (2 * (1 - β) * (t - τ))
    let v : ℝ → ℝ := fun t => ∑' k : ℕ, (k : ℝ) ^ 2 * clonePmf n β t k - m t ^ 2
    have hmp : ∀ᶠ t in atTop, 0 < m t := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact cloneMean_pos hn hβ0 ht
    have hqp : ∀ᶠ t in atTop, 0 < q t := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact exponentialMoment_pos hn (2 * (1 - β)) ht
    have hmlog : Tendsto (fun t => log (m t) / t) atTop
        (𝓝 (max (1 - β - δ) 0)) := log_cloneMean_max hn hδ hβ0 hβ
    have hqlog : Tendsto (fun t => log (q t) / t) atTop
        (𝓝 (2 * (1 - β) - δ)) := log_exponentialMoment hn hδ h.le
    have hmq : Tendsto (fun t => m t / q t) atTop (𝓝 0) := by
      refine tendsto_zero_of_log_neg ((hmp.and hqp).mono fun t ht => div_pos ht.1 ht.2)
        (log_ratio hmp hqp hmlog hqlog) ?_
      rcases le_or_gt δ (1 - β) with hd | hd
      · rw [max_eq_left (by linarith : 0 ≤ 1 - β - δ)]
        linarith
      · rw [max_eq_right (by linarith : 1 - β - δ ≤ 0)]
        linarith
    have hm2q : Tendsto (fun t => m t ^ 2 / q t) atTop (𝓝 0) := by
      rcases (growthExponent_nonneg hn hδ).eq_or_lt with hd | hd
      · have hzero : δ = 0 := hd.symm
        subst δ
        exact meanSquare_ratio_zero_growth hn hδ hβ0 hβ
      · refine tendsto_zero_of_log_neg
          ((hmp.and hqp).mono fun t ht => div_pos (pow_pos ht.1 2) ht.2)
          (log_ratio (hmp.mono fun t ht => pow_pos ht 2) hqp (log_square hmlog) hqlog) ?_
        rcases le_or_gt δ (1 - β) with hd' | hd'
        · rw [max_eq_left (by linarith : 0 ≤ 1 - β - δ)]
          linarith
        · rw [max_eq_right (by linarith : 1 - β - δ ≤ 0)]
          linarith
    have hvq : Tendsto (fun t => v t / q t) atTop (𝓝 (2 / (1 - β))) :=
      variance_ratio hn hβ0 hβ hmq hm2q
    have hcp : 0 < 2 / (1 - β) := div_pos two_pos (by linarith)
    have hvp : ∀ᶠ t in atTop, 0 < v t := by
      filter_upwards [hqp, hvq.eventually (lt_mem_nhds hcp)] with t hqt hvt
      have hh := mul_pos hvt hqt
      rwa [div_mul_cancel₀ _ hqt.ne'] at hh
    exact exists_subexponential_factor hvp (log_mul_from_ratio hvq hcp hqp hqlog)

end WantedExt.Biology.CancerGenomics.UniversalCloneSizeWanted
