/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson
import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.Statistics.BernoulliMLE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reproduction number from one-to-one transmission trials

`WantedExt.Biology.OneToOneTransmissionWanted.transmissionCount` counts transmissions.
`WantedExt.Biology.OneToOneTransmissionWanted.reproductionNumber` extends the odds map
at probability one, and `WantedExt.Biology.OneToOneTransmissionWanted.reproductionLikelihood`
is the corresponding binomial likelihood.

## Main results

`WantedExt.Biology.OneToOneTransmissionWanted.reproductionNumber_from_oneToOne_trials`
proves the transmission probability and count law, the odds bijections, unique likelihood
maximizers and the limit at infinity, and transformed Clopper–Pearson coverage and endpoints.
The proof reuses exponential race, independent event count and Bernoulli likelihood results.

## References

H. Nishiura, H.-L. Yen and B. J. Cowling, "Sample size considerations for one-to-one
animal transmission studies of the influenza A viruses", PLoS ONE 8 (2013), e55358,
Materials and Methods, Eqs. (1)–(7) and the text after them,
https://doi.org/10.1371/journal.pone.0055358.
-/

@[expose] public section

namespace WantedExt.Biology.OneToOneTransmissionWanted

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Probability.Statistics.ExactTests
open scoped ENNReal Topology

/-- Number of pairs in which infection occurs before recovery. -/
noncomputable def transmissionCount {Ω : Type*} (n : ℕ)
    (infection recovery : Fin n → Ω → ℝ) (ω : Ω) : ℕ := by
  classical
  exact ∑ i, if infection i ω < recovery i ω then 1 else 0

/-- The odds transformation, extended to an infinite reproduction number at probability one. -/
noncomputable def reproductionNumber (p : unitInterval) : ℝ≥0∞ :=
  if (p : ℝ) = 1 then ⊤ else ENNReal.ofReal ((p : ℝ) / (1 - (p : ℝ)))

/-- For `n` pairs, `k` pairs with transmission and `r ∈ [0, ∞]`, the binomial probability
`C(n, k) (r/(r+1))^k (1/(r+1))^(n-k)` of `k` successes in `n` independent trials with success
probability `r/(r+1)`; at `r = ∞` it takes its limit, `1` if `k = n` and `0` otherwise. -/
noncomputable def reproductionLikelihood (n k : ℕ) (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then (if k = n then 1 else 0)
  else (n.choose k : ℝ) * (r.toReal / (r.toReal + 1)) ^ k *
    (1 / (r.toReal + 1)) ^ (n - k)

private lemma odds_nonneg (p : unitInterval) : 0 ≤ (p : ℝ) / (1 - (p : ℝ)) :=
  div_nonneg p.2.1 (sub_nonneg.mpr p.2.2)

private lemma reproductionNumber_eq_top (p : unitInterval) :
    reproductionNumber p = ⊤ ↔ (p : ℝ) = 1 := by
  simp [reproductionNumber]

private lemma reproductionNumber_le_iff (p q : unitInterval) :
    reproductionNumber p ≤ reproductionNumber q ↔ (p : ℝ) ≤ (q : ℝ) := by
  by_cases hq : (q : ℝ) = 1
  · simp [reproductionNumber, hq, p.2.2]
  by_cases hp : (p : ℝ) = 1
  · simp [reproductionNumber, hp, hq, not_le.mpr (lt_of_le_of_ne q.2.2 hq)]
  have hp' : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp)
  have hq' : 0 < 1 - (q : ℝ) := sub_pos.mpr (lt_of_le_of_ne q.2.2 hq)
  rw [reproductionNumber, reproductionNumber, ite_eq_right hp, ite_eq_right hq,
    ENNReal.ofReal_le_ofReal_iff (odds_nonneg q), div_le_div_iff₀ hp' hq']
  constructor <;> intro h <;> nlinarith

private lemma reproductionNumber_eq_zero (p : unitInterval) :
    reproductionNumber p = 0 ↔ (p : ℝ) = 0 := by
  by_cases hp : (p : ℝ) = 1
  · simp [reproductionNumber, hp]
  rw [reproductionNumber, ite_eq_right hp, ENNReal.ofReal_eq_zero]
  have hp' : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp)
  constructor
  · intro h
    have := (div_le_iff₀ hp').mp h
    nlinarith [p.2.1]
  · intro h
    simp [h]

private lemma reproductionNumber_bijective : Function.Bijective reproductionNumber := by
  constructor
  · intro p q h
    apply Subtype.ext
    exact le_antisymm ((reproductionNumber_le_iff p q).mp h.le)
      ((reproductionNumber_le_iff q p).mp h.ge)
  · intro r
    by_cases hr : r = ⊤
    · exact ⟨1, by simp [reproductionNumber, hr]⟩
    let x := r.toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    have hx1 : 0 < x + 1 := by linarith
    have hp0 : 0 ≤ x / (x + 1) := div_nonneg hx hx1.le
    have hp1 : x / (x + 1) < 1 := (div_lt_one hx1).mpr (by linarith)
    refine ⟨⟨x / (x + 1), hp0, hp1.le⟩, ?_⟩
    rw [reproductionNumber, ite_eq_right hp1.ne, show x / (x + 1) / (1 - x / (x + 1)) = x by
      field_simp; ring]
    exact ENNReal.ofReal_toReal hr

private lemma odds_bijOn :
    BijOn (fun p : ℝ => p / (1 - p)) (Ico 0 1) (Ici 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact div_nonneg hp.1 (sub_nonneg.mpr hp.2.le)
  · intro p hp q hq he
    apply le_antisymm
    · have := (div_le_div_iff₀ (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)).mp he.le
      nlinarith
    · have := (div_le_div_iff₀ (sub_pos.mpr hq.2) (sub_pos.mpr hp.2)).mp he.ge
      nlinarith
  · intro r hr
    have hr1 : 0 < r + 1 := by linarith [show 0 ≤ r from hr]
    refine ⟨r / (r + 1), ⟨div_nonneg hr hr1.le, (div_lt_one hr1).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring

private lemma reproductionLikelihood_odds (n k : ℕ) (hk : k ≤ n) (p : unitInterval) :
    reproductionLikelihood n k (reproductionNumber p) = (binomial n p).real {k} := by
  by_cases hp : (p : ℝ) = 1
  · simp only [reproductionNumber, hp, ite_true, reproductionLikelihood,
      binomial_real_singleton, one_pow, mul_one, sub_self]
    by_cases hkn : k = n
    · simp [hkn]
    · have : n - k ≠ 0 := by omega
      simp [hkn, this]
  have hp' : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp)
  have he : (p : ℝ) / (1 - (p : ℝ)) + 1 = 1 / (1 - (p : ℝ)) := by field_simp; ring
  simp only [reproductionNumber, ite_eq_right hp, reproductionLikelihood,
    ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal (odds_nonneg p),
    binomial_real_singleton]
  have he1 : (p : ℝ) / (1 - (p : ℝ)) / (1 / (1 - (p : ℝ))) = (p : ℝ) := by
    field_simp
  rw [he, he1, one_div_one_div]

private lemma count_eq_ncard {Ω : Type*} (n : ℕ)
    (infection recovery : Fin n → Ω → ℝ) (ω : Ω) :
    transmissionCount n infection recovery ω = {i | infection i ω < recovery i ω}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  rfl

private lemma count_hasLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (q : unitInterval)
    (infection recovery : Fin n → Ω → ℝ)
    (hInfection : ∀ i, AEMeasurable (infection i) μ)
    (hRecovery : ∀ i, AEMeasurable (recovery i) μ)
    (hPairs : iIndepFun (fun i ω => (infection i ω, recovery i ω)) μ)
    (hq : ∀ i, μ.real {ω | infection i ω < recovery i ω} = (q : ℝ)) :
    HasLaw (transmissionCount n infection recovery) (binomial n q) μ := by
  classical
  let f i := (hInfection i).mk (infection i)
  let g i := (hRecovery i).mk (recovery i)
  have hf i : Measurable (f i) := (hInfection i).measurable_mk
  have hg i : Measurable (g i) := (hRecovery i).measurable_mk
  have hfg i : (fun ω => (infection i ω, recovery i ω)) =ᵐ[μ]
      (fun ω => (f i ω, g i ω)) :=
    ((hInfection i).ae_eq_mk.prodMk (hRecovery i).ae_eq_mk)
  have hind := hPairs.congr hfg
  let E i := {ω | f i ω < g i ω}
  have hE i : MeasurableSet (E i) := measurableSet_lt (hf i) (hg i)
  have hEvents : iIndepSet E μ := by
    apply (iIndepSet_iff_meas_biInter hE).mpr
    intro s
    exact hind.measure_inter_preimage_eq_mul s
      (sets := fun _ => {p : ℝ × ℝ | p.1 < p.2})
      (fun _ _ => measurableSet_lt measurable_fst measurable_snd)
  have hEq i : μ.real (E i) = (q : ℝ) := by
    rw [← hq i]
    apply measureReal_congr
    filter_upwards [(hInfection i).ae_eq_mk, (hRecovery i).ae_eq_mk] with ω hI hR
    simp only [E, Set.mem_ofPred_eq, f, g, hI, hR]
  have hlaw := hEvents.hasLaw_ncard_binomial hE hEq
  apply hlaw.congr
  filter_upwards [ae_all_iff.mpr (fun i => (hInfection i).ae_eq_mk),
    ae_all_iff.mpr (fun i => (hRecovery i).ae_eq_mk)] with ω hI hR
  rw [count_eq_ncard]
  congr 1
  ext i
  simp only [E, Set.mem_ofPred_eq, f, g, hI i, hR i]

private lemma confidence_endpoints (n : ℕ) (k : ℕ) (hk : k ≤ n)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ < ⊤ ∧
    (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ = 0 ↔ k = 0) ∧
    (reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc n k α⟩ = ⊤ ↔ k = n) := by
  have hα2 : α < 2 := by linarith
  have hL : clopperPearsonLower n k α < 1 := by
    by_cases hk0 : k = 0
    · simp [hk0, clopperPearsonLower_zero n hα2.le]
    · exact (clopperPearsonLower_mem_Ioo (by omega) hk hα0 hα2).2
  refine ⟨lt_top_iff_ne_top.mpr (fun h => hL.ne ((reproductionNumber_eq_top _).mp h)), ?_, ?_⟩
  · rw [reproductionNumber_eq_zero]
    constructor
    · intro h
      by_contra hk0
      have := (clopperPearsonLower_mem_Ioo (by omega) hk hα0 hα2).1
      linarith
    · rintro rfl
      exact clopperPearsonLower_zero n hα2.le
  · rw [reproductionNumber_eq_top]
    constructor
    · intro h
      by_contra hkn
      have := (clopperPearsonUpper_mem_Ioo (lt_of_le_of_ne hk hkn) hα0 hα2).2
      linarith
    · rintro rfl
      exact clopperPearsonUpper_self _ hα2.le

private lemma binomial_unique_max (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : k ≤ n)
    (pHat : unitInterval) (hpHat : (pHat : ℝ) = (k : ℝ) / (n : ℝ)) :
    ∀ p : unitInterval,
      ((∀ p' : unitInterval, (binomial n p').real {k} ≤ (binomial n p).real {k}) ↔
        p = pHat) := by
  let x : Fin n → Bool := fun i => decide (i.val < k)
  have hcard : (Finset.univ.filter (fun i => x i = true)).card = k := by
    simp [x, Fin.card_filter_val_lt, min_eq_right hk]
  have hsample : MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportion x =
      (pHat : ℝ) := by
    simp only [MathlibExt.Probability.Statistics.BernoulliMLE.sampleProportion, hcard, hpHat]
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hmax (p : unitInterval) : (binomial n p).real {k} ≤ (binomial n pHat).real {k} := by
    have h := MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood_le x hn p.2
    simp only [MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood_eq_pow,
      hcard, hsample] at h
    simpa only [binomial_real_singleton, mul_assoc] using mul_le_mul_of_nonneg_left h hc.le
  have hstrict (p : unitInterval) (hne : p ≠ pHat) :
      (binomial n p).real {k} < (binomial n pHat).real {k} := by
    have hne' : (p : ℝ) ≠ (pHat : ℝ) := fun h => hne (Subtype.ext h)
    by_cases hk0 : k = 0
    · have hph : (pHat : ℝ) = 0 := by simp [hpHat, hk0]
      have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (hne'.trans_eq hph).symm
      simp only [hk0, binomial_real_zero, hph, sub_zero, one_pow]
      exact pow_lt_one₀ (sub_nonneg.mpr p.2.2) (by linarith) hn.ne'
    by_cases hkn : k = n
    · have hph : (pHat : ℝ) = 1 := by simp [hpHat, hkn, hn.ne']
      simp only [hkn, binomial_real_self, hph, one_pow]
      exact pow_lt_one₀ p.2.1 (lt_of_le_of_ne p.2.2 (hne'.trans_eq hph)) hn.ne'
    have h := MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood_lt_of_ne
      x hn p.2 (by omega) (by omega) (hsample ▸ hne')
    simp only [MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood_eq_pow,
      hcard, hsample] at h
    simpa only [binomial_real_singleton, mul_assoc] using mul_lt_mul_of_pos_left h hc
  intro p
  constructor
  · intro h
    by_contra hne
    exact (not_lt_of_ge (h pHat)) (hstrict p hne)
  · rintro rfl
    exact hmax

private lemma reproductionLikelihood_limit (n k : ℕ) (hk : k ≤ n) :
    Tendsto (fun r : ℝ => reproductionLikelihood n k (ENNReal.ofReal r)) atTop
      (𝓝 (reproductionLikelihood n k ⊤)) := by
  have hAdd : Tendsto (fun r : ℝ => r + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun r hr => by linarith⟩
  have hInv : Tendsto (fun r : ℝ => 1 / (r + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hAdd)
  have hFrac : Tendsto (fun r : ℝ => r / (r + 1)) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => 1 - 1 / (r + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInv
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have : r + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => (n.choose k : ℝ) * (r / (r + 1)) ^ k *
      (1 / (r + 1)) ^ (n - k)) atTop (𝓝 ((n.choose k : ℝ) * 1 ^ k * 0 ^ (n - k))) :=
    (tendsto_const_nhds.mul (hFrac.pow k)).mul (hInv.pow (n - k))
  have hvalue : (n.choose k : ℝ) * 1 ^ k * 0 ^ (n - k) =
      reproductionLikelihood n k ⊤ := by
    by_cases hkn : k = n
    · simp [reproductionLikelihood, hkn]
    · have : n - k ≠ 0 := by omega
      simp [reproductionLikelihood, hkn, this]
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  simp [reproductionLikelihood, ENNReal.toReal_ofReal hr]

/-- **Reproduction number from one-to-one transmission trials.** In each closed pair, one
individual is infectious and one is susceptible. The independent exponential infection and
recovery clocks have rates `R₀ > 0` and `1`, respectively. For population size two, the
per-susceptible contact rate `R₀ / (N - 1)` is `R₀`. Independence of the clock pairs models
separate experiments with the same parameter. Transmission means infection before recovery.
The deterministic prerequisite `MathlibExt.Biology.Epidemiology.SIR.IsSolution` supplies the
SIR terminology; the stochastic clock assumptions are stated separately here.

The common transmission probability is `q = R₀ / (R₀ + 1)`, with inverse `R₀ = q / (1 - q)`.
The count has the binomial law and likelihood below. The odds map bijects `[0, 1)` with the
nonnegative reals and extends to a bijection onto the nonnegative extended reals. For `n > 0`,
the unique likelihood maximizer in this parameter closure is `k / (n - k)` when `k < n`, and
infinity when `k = n`; zero successes give the boundary estimate zero. The likelihood at
infinity is its limit along finite parameters. With the Clopper–Pearson limits from
`MathlibExt.Probability.Statistics.ExactTests.ClopperPearson` (whose tail equations, endpoint
conventions, ordering and coverage are proved there), the `R₀` confidence interval is their
image under the same odds map with identical coverage. All-success observations have a finite
lower limit and infinite upper limit; zero successes have lower limit zero. The positive trial
count and confidence level conditions make the estimation and confidence statements
nondegenerate.

Source: H. Nishiura, H.-L. Yen and B. J. Cowling, "Sample size considerations for one-to-one
animal transmission studies of the influenza A viruses", PLoS ONE 8 (2013), e55358,
Materials and Methods, Eqs. (1)–(7) and the text after them,
https://doi.org/10.1371/journal.pone.0055358. The source does not prove that the odds map is
bijective, that the maximum-likelihood maximisers are unique, that the likelihood at infinity
is its limit along finite parameters, or the converse and finiteness endpoint facts (a finite
lower limit for every `k`, lower limit zero only if `k = 0`, upper limit infinite only if
`k = n`). -/
public theorem reproductionNumber_from_oneToOne_trials
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (infection recovery : Fin n → Ω → ℝ)
    (hInfection : ∀ i, HasLaw (infection i) (expMeasure R₀) μ)
    (hRecovery : ∀ i, HasLaw (recovery i) (expMeasure 1) μ)
    (hClocks : ∀ i, IndepFun (infection i) (recovery i) μ)
    (hPairs : iIndepFun (fun i ω => (infection i ω, recovery i ω)) μ) :
    ∃ q : unitInterval,
      (0 < (q : ℝ) ∧ (q : ℝ) < 1) ∧
      (∀ i, μ.real {ω | infection i ω < recovery i ω} = (q : ℝ)) ∧
      (q : ℝ) = R₀ / (R₀ + 1) ∧
      R₀ = (q : ℝ) / (1 - (q : ℝ)) ∧
      HasLaw (transmissionCount n infection recovery) (binomial n q) μ ∧
      (∀ k : ℕ, k ≤ n →
        μ.real {ω | transmissionCount n infection recovery ω = k} =
          (n.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) ∧
        μ.real {ω | transmissionCount n infection recovery ω = k} =
          (n.choose k : ℝ) * (R₀ / (R₀ + 1)) ^ k * (1 / (R₀ + 1)) ^ (n - k) ∧
        μ.real {ω | transmissionCount n infection recovery ω = k} =
          reproductionLikelihood n k (ENNReal.ofReal R₀)) ∧
      BijOn (fun p : ℝ => p / (1 - p)) (Ico 0 1) (Ici 0) ∧
      Function.Bijective reproductionNumber ∧
      (∀ k : ℕ, k ≤ n →
        ∃ pHat : unitInterval, (pHat : ℝ) = (k : ℝ) / (n : ℝ) ∧
          (∀ p : unitInterval,
            ((∀ p' : unitInterval,
              (binomial n p').real {k} ≤ (binomial n p).real {k}) ↔ p = pHat)) ∧
          reproductionNumber pHat =
            (if k = n then ⊤ else ENNReal.ofReal ((k : ℝ) / ((n : ℝ) - (k : ℝ)))) ∧
          (∀ r : ℝ≥0∞,
            ((∀ r' : ℝ≥0∞,
              reproductionLikelihood n k r' ≤ reproductionLikelihood n k r) ↔
              r = reproductionNumber pHat)) ∧
          Tendsto (fun r : ℝ => reproductionLikelihood n k (ENNReal.ofReal r)) atTop
            (𝓝 (reproductionLikelihood n k ⊤))) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        (∀ k : ℕ, k ≤ n → ∀ p : unitInterval,
          (clopperPearsonLower n k α ≤ (p : ℝ) ∧
            (p : ℝ) ≤ clopperPearsonUpper n k α) ↔
            (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ ≤
              reproductionNumber p ∧
              reproductionNumber p ≤
                reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc n k α⟩)) ∧
        (1 - α ≤ μ.real {ω |
          reproductionNumber
              ⟨_, clopperPearsonLower_mem_Icc n
                (transmissionCount n infection recovery ω) α⟩ ≤
            ENNReal.ofReal R₀ ∧
          ENNReal.ofReal R₀ ≤
            reproductionNumber
              ⟨_, clopperPearsonUpper_mem_Icc n
                (transmissionCount n infection recovery ω) α⟩}) ∧
        (∀ k : ℕ, k ≤ n →
          reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ < ⊤ ∧
          (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ = 0 ↔ k = 0) ∧
          (reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc n k α⟩ = ⊤ ↔ k = n)))
    := by
  classical
  have hR1 : 0 < R₀ + 1 := by linarith
  let q : unitInterval := ⟨R₀ / (R₀ + 1), div_nonneg hR₀.le hR1.le,
    ((div_le_one hR1).mpr (by linarith))⟩
  have hq : (q : ℝ) = R₀ / (R₀ + 1) := rfl
  have hq0 : 0 < (q : ℝ) := div_pos hR₀ hR1
  have hq1 : (q : ℝ) < 1 := (div_lt_one hR1).mpr (by linarith)
  have hOne : 1 - (q : ℝ) = 1 / (R₀ + 1) := by
    rw [hq]
    field_simp
    ring
  have hInverse : R₀ = (q : ℝ) / (1 - (q : ℝ)) := by
    rw [hOne, hq]
    field_simp
  have hNumber : reproductionNumber q = ENNReal.ofReal R₀ := by
    rw [reproductionNumber, ite_eq_right hq1.ne, ← hInverse]
  have hProb (i : Fin n) : μ.real {ω | infection i ω < recovery i ω} = (q : ℝ) :=
    measureReal_lt_of_hasLaw_expMeasure hR₀ zero_lt_one (hInfection i) (hRecovery i) (hClocks i)
  have hLaw : HasLaw (transmissionCount n infection recovery) (binomial n q) μ :=
    count_hasLaw μ n q infection recovery (fun i => (hInfection i).aemeasurable)
      (fun i => (hRecovery i).aemeasurable) hPairs hProb
  have hMass (k : ℕ) : μ.real {ω | transmissionCount n infection recovery ω = k} =
      (n.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (n - k) := by
    exact (hLaw.measureReal_eq (measurableSet_singleton k)).trans (binomial_real_singleton n k q)
  refine ⟨q, ⟨hq0, hq1⟩, hProb, hq, hInverse, hLaw, ?_, odds_bijOn,
    reproductionNumber_bijective, ?_, ?_⟩
  · intro k hk
    refine ⟨hMass k, ?_, ?_⟩
    · have h := hMass k
      rw [hOne, hq] at h
      exact h
    · rw [← hNumber, reproductionLikelihood_odds n k hk, binomial_real_singleton]
      exact hMass k
  · intro k hk
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    let pHat : unitInterval := ⟨(k : ℝ) / (n : ℝ),
      div_nonneg (Nat.cast_nonneg k) hnR.le, (div_le_one hnR).mpr (by exact_mod_cast hk)⟩
    have hpHat : (pHat : ℝ) = (k : ℝ) / (n : ℝ) := rfl
    have hMax := binomial_unique_max n hn k hk pHat hpHat
    refine ⟨pHat, hpHat, hMax, ?_, ?_, reproductionLikelihood_limit n k hk⟩
    · by_cases hkn : k = n
      · have hp1 : (pHat : ℝ) = 1 := by simp [hpHat, hkn, hn.ne']
        simp [reproductionNumber, hkn, hp1]
      · have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_le_of_ne hk hkn
        have hp1 : (pHat : ℝ) < 1 := (div_lt_one hnR).mpr hlt
        rw [ite_eq_right hkn, reproductionNumber, ite_eq_right hp1.ne, hpHat]
        congr 1
        field_simp
    · intro r
      obtain ⟨p, rfl⟩ := reproductionNumber_bijective.surjective r
      constructor
      · intro h
        have hp : p = pHat := (hMax p).mp (fun p' => by
          simpa only [reproductionLikelihood_odds n k hk] using h (reproductionNumber p'))
        exact congrArg reproductionNumber hp
      · intro h r'
        obtain ⟨p', rfl⟩ := reproductionNumber_bijective.surjective r'
        have hp : p = pHat := reproductionNumber_bijective.injective h
        simpa only [reproductionLikelihood_odds n k hk, hp] using (hMax pHat).mpr rfl p'
  · intro α hα0 hα1
    have hBounds (k : ℕ) (p : unitInterval) :
        (clopperPearsonLower n k α ≤ (p : ℝ) ∧ (p : ℝ) ≤ clopperPearsonUpper n k α) ↔
        (reproductionNumber ⟨_, clopperPearsonLower_mem_Icc n k α⟩ ≤ reproductionNumber p ∧
          reproductionNumber p ≤ reproductionNumber ⟨_, clopperPearsonUpper_mem_Icc n k α⟩) :=
      (and_congr
        (reproductionNumber_le_iff ⟨_, clopperPearsonLower_mem_Icc n k α⟩ p)
        (reproductionNumber_le_iff p ⟨_, clopperPearsonUpper_mem_Icc n k α⟩)).symm
    refine ⟨fun k _ p => hBounds k p, ?_, fun k hk => confidence_endpoints n k hk α hα0 hα1⟩
    simpa only [← hNumber, ← hBounds] using clopperPearson_coverage hLaw hα0 hα1

end WantedExt.Biology.OneToOneTransmissionWanted
