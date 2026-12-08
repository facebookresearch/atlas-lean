/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Real
import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
import CSLibExt.MachineLearning.Bandit.RegretDecomposition
import MathlibExt.InformationTheory.BretagnolleHuber
import MathlibExt.InformationTheory.ScalarGaussianKL

/-!
# The Lai–Robbins asymptotic lower bound

Let `ℰ = ℳ_1 × ⋯ × ℳ_k` be a class of stochastic `k`-armed bandits whose arm distributions have
finite means. A policy is consistent over `ℰ` if its regret is `o(n ^ p)` on every bandit of `ℰ`
for every `p > 0` (`IsConsistent`). For such a policy, every bandit `ν ∈ ℰ` and every suboptimal
arm `i`, the expected number of pulls of arm `i` grows at least like `log n / d_inf`, where
`d_inf = inf {KL(P_i, P') : P' ∈ ℳ_i, μ(P') > μ*}` (`dInf`), so the regret grows at least like
`∑_i Δ_i log n / d_inf`; for unit-variance Gaussian arms, `d_inf = Δ_i ^ 2 / 2`
(Lattimore and Szepesvári, Theorem 16.2).

## Main definitions

* `IsConsistent ℳ π`: the policy `π` is consistent over the class `ℳ_1 × ⋯ × ℳ_k`.
* `dInf P μstar ℳ`: the infimum of `KL(P, P')` over the laws `P' ∈ ℳ` of mean larger than
  `μstar`, in `[0, ∞]`, with `inf ∅ = ∞`.

## Main statements

* `IsConsistent.le_liminf_div_log`: the Lai–Robbins lower bounds on the pull counts and on the
  regret, and their Gaussian form.

## Proof outline

For a suboptimal arm `i` and a law `P' ∈ ℳ_i` of mean `μ' > μ*`, let `ν'` be the bandit `ν` with
the law of arm `i` replaced by `P'`, a bandit of `ℰ` in which arm `i` is the only optimal arm.
* The divergence decomposition gives `D(ℙ_{ν,π}, ℙ_{ν',π}) = 𝔼_ν[T_i(n)] KL(P_i, P')`.
* With `A = {T_i(n) ≥ n / 2}`, the regret decomposition and Markov's inequality give
  `R_n(ν) ≥ Δ_i (n / 2) ℙ_ν(A)` and `R_n(ν') ≥ (μ' - μ*) (n / 2) ℙ_{ν'}(Aᶜ)`, and the
  Bretagnolle–Huber inequality gives
  `R_n(ν) + R_n(ν') ≥ (n / 4) min (Δ_i, μ' - μ*) exp (-𝔼_ν[T_i(n)] KL(P_i, P'))` (`key`).
* As `R_n(ν) + R_n(ν') = o(n ^ p)` for every `p > 0`, taking logarithms gives
  `𝔼_ν[T_i(n)] ≥ c log n` for large `n`, for every `c < 1 / KL(P_i, P')`
  (`eventually_mul_log_le`); the infimum over `P'` gives the bound with `d_inf`.
* The regret decomposition `R_n = ∑_i Δ_i 𝔼[T_i(n)]` and the superadditivity of the lower limit
  give the bound on the regret.
* For unit-variance Gaussians, `KL(N(μ_i, 1), N(μ', 1)) = (μ_i - μ') ^ 2 / 2`, whose infimum over
  `μ' > μ*` is `Δ_i ^ 2 / 2`.

## Conventions

Arms are indexed by `Fin k`, the arm `i ∈ {1, …, k}` of the source being stored as `i - 1`, as in
the module `CSLibExt.MachineLearning.Bandit.CanonicalModel`. The lower limits are taken in
`[0, ∞]` (`ℝ≥0∞`), whose inverse has `1 / 0 = ∞` and `1 / ∞ = 0`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Definition 16.1 (consistency), the definition of `d_inf` and Theorem 16.2 with its proof
  (Section 16.1), which uses Lemma 15.1 (the divergence decomposition), Theorem 14.2 (the
  Bretagnolle–Huber inequality) and Lemma 4.5 (the regret decomposition).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset Asymptotics
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/- The policy `π` is consistent over the class `ℰ = ℳ_1 × ⋯ × ℳ_k` of the bandits whose arm `i`
has its law in `ℳ i`: on every bandit of `ℰ` and for every `p > 0`, its regret is `o(n ^ p)`
(Lattimore and Szepesvári, Definition 16.1). -/
def IsConsistent [NeZero k] (ℳ : Fin k → Set (Measure ℝ)) (π : Policy k) : Prop :=
  ∀ ν : StochasticBandit k, (∀ i, ν.law i ∈ ℳ i) → ∀ p : ℝ, 0 < p →
    (fun n : ℕ ↦ regret ν π n) =o[atTop] fun n ↦ (n : ℝ) ^ p

/- `d_inf(P, μ*, ℳ) = inf {KL(P, P') : P' ∈ ℳ, μ(P') > μ*}`, in `[0, ∞]`, where `μ(P')` is the
mean `∫ x dP'(x)`; the infimum of the empty set is `∞`. -/
noncomputable def dInf (P : Measure ℝ) (μstar : ℝ) (ℳ : Set (Measure ℝ)) : ℝ≥0∞ :=
  ⨅ P' ∈ ℳ, ⨅ (_ : μstar < ∫ x, x ∂P'), klDiv P P'

namespace StochasticBandit

/- The bandit `ν` with the law of arm `i` replaced by `Q`. -/
private noncomputable def updateArm (ν : StochasticBandit k) (i : Fin k) (Q : Measure ℝ)
    [hQ : IsProbabilityMeasure Q] : StochasticBandit k where
  law := Function.update ν.law i Q
  isProbabilityMeasure_law j := by
    by_cases h : j = i
    · subst h
      simpa using hQ
    · simpa [Function.update_of_ne h] using ν.isProbabilityMeasure_law j

private theorem updateArm_law_self (ν : StochasticBandit k) (i : Fin k) (Q : Measure ℝ)
    [IsProbabilityMeasure Q] : (ν.updateArm i Q).law i = Q :=
  Function.update_self _ _ _

private theorem updateArm_law_of_ne (ν : StochasticBandit k) {i j : Fin k} (h : j ≠ i)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] : (ν.updateArm i Q).law j = ν.law j :=
  Function.update_of_ne h _ _

end StochasticBandit

open StochasticBandit

/- Each term `Δ_i 𝔼[T_i(n)]` of the regret decomposition is at most the regret. -/
private theorem gap_mul_le_regret [NeZero k] (ν : StochasticBandit k) (π : Policy k)
    (hν : ν.HasFiniteMeans) (n : ℕ) (i : Fin k) :
    (ν.maxMean - ν.mean i) * ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n ≤ regret ν π n := by
  rw [regret_eq_sum_sub_mul_integral_pullCount ν π hν n]
  exact single_le_sum (f := fun j ↦ (ν.maxMean - ν.mean j) *
      ∫ h, (pullCount j h : ℝ) ∂canonicalLaw ν π n)
    (fun j _ ↦ mul_nonneg (sub_nonneg.2 (ν.mean_le_maxMean j))
      (integral_nonneg fun h ↦ Nat.cast_nonneg _)) (mem_univ i)

/- If arm `i` has a mean larger than `μstar` and every other arm a mean at most `μstar`, the
regret is at least `(μ_i - μstar) 𝔼[n - T_i(n)]`. -/
private theorem sub_mul_le_regret [NeZero k] (ν : StochasticBandit k) (π : Policy k)
    (hν : ν.HasFiniteMeans) (n : ℕ) (i : Fin k) {μstar : ℝ}
    (hj : ∀ j, j ≠ i → ν.mean j ≤ μstar) (hi : μstar < ν.mean i) :
    (ν.mean i - μstar) * ∫ h, ((n : ℝ) - pullCount i h) ∂canonicalLaw ν π n ≤
      regret ν π n := by
  set P := canonicalLaw ν π n
  have hle : ∀ j, ν.mean j ≤ ν.mean i := fun j ↦ by
    by_cases h : j = i
    · rw [h]
    · exact (hj j h).trans hi.le
  have hmax : ν.maxMean = ν.mean i :=
    le_antisymm (sup'_le _ _ fun j _ ↦ hle j) (ν.mean_le_maxMean i)
  have hsum : ∫ h, ((n : ℝ) - pullCount i h) ∂P =
      ∑ j ∈ univ.erase i, ∫ h, (pullCount j h : ℝ) ∂P := by
    rw [← integral_finsetSum _ fun j _ ↦ integrable_pullCount P j]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    have hn : (n : ℝ) = ∑ j, (pullCount j h : ℝ) := by
      rw [← Nat.cast_sum, sum_pullCount]
    simp only
    rw [hn, ← add_sum_erase _ _ (mem_univ i)]
    ring
  rw [regret_eq_sum_sub_mul_integral_pullCount ν π hν n, hmax, hsum, mul_sum]
  calc ∑ j ∈ univ.erase i, (ν.mean i - μstar) * ∫ h, (pullCount j h : ℝ) ∂P
      ≤ ∑ j ∈ univ.erase i, (ν.mean i - ν.mean j) * ∫ h, (pullCount j h : ℝ) ∂P :=
        sum_le_sum fun j hj' ↦ mul_le_mul_of_nonneg_right
          (by linarith [hj j (ne_of_mem_erase hj')]) (integral_nonneg fun h ↦ Nat.cast_nonneg _)
    _ ≤ ∑ j, (ν.mean i - ν.mean j) * ∫ h, (pullCount j h : ℝ) ∂P :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ ↦
          mul_nonneg (sub_nonneg.2 (hle j)) (integral_nonneg fun h ↦ Nat.cast_nonneg _)

/- The key inequality of the proof of Lattimore and Szepesvári, Theorem 16.2: for a law `Q` of
mean larger than `μ*` and finite divergence from the law of arm `i`, with `ν'` the bandit `ν`
with arm `i` replaced by `Q`,
`(n / 4) min (Δ_i, μ(Q) - μ*) exp (-𝔼_ν[T_i(n)] KL(P_i, Q)) ≤ R_n(ν) + R_n(ν')`. -/
private theorem key [NeZero k] (ν : StochasticBandit k) (hν : ν.HasFiniteMeans) (π : Policy k)
    (i : Fin k) (Q : Measure ℝ) [IsProbabilityMeasure Q] (hQ : Integrable (fun x : ℝ ↦ x) Q)
    (hμ : ν.maxMean < ∫ x, x ∂Q) (hD : klDiv (ν.law i) Q ≠ ∞) (n : ℕ) :
    (n : ℝ) / 4 * min (ν.maxMean - ν.mean i) ((∫ x, x ∂Q) - ν.maxMean) *
        Real.exp (-((∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n) * (klDiv (ν.law i) Q).toReal)) ≤
      regret ν π n + regret (ν.updateArm i Q) π n := by
  set ν' := ν.updateArm i Q
  set P := canonicalLaw ν π n
  set P' := canonicalLaw ν' π n
  set e := ∫ h, (pullCount i h : ℝ) ∂P
  set d := (klDiv (ν.law i) Q).toReal
  set Δ := ν.maxMean - ν.mean i
  set m := min Δ ((∫ x, x ∂Q) - ν.maxMean)
  have hΔ : 0 ≤ Δ := sub_nonneg.2 (ν.mean_le_maxMean i)
  -- The bandit `ν'` has finite means, and arm `i` is its only optimal arm.
  have hν' : ν'.HasFiniteMeans := fun j ↦ by
    by_cases h : j = i
    · rw [h, show ν'.law i = Q from updateArm_law_self ν i Q]
      exact hQ
    · rw [show ν'.law j = ν.law j from updateArm_law_of_ne ν h Q]
      exact hν j
  have hmean_i : ν'.mean i = ∫ x, x ∂Q := by
    simp only [StochasticBandit.mean, ν', updateArm_law_self]
  have hmean_j : ∀ j, j ≠ i → ν'.mean j ≤ ν.maxMean := fun j h ↦ by
    simp only [StochasticBandit.mean, ν', updateArm_law_of_ne ν h Q]
    exact ν.mean_le_maxMean j
  -- The two regret bounds.
  have hR := gap_mul_le_regret ν π hν n i
  have hR' := sub_mul_le_regret ν' π hν' n i hmean_j (hmean_i ▸ hμ)
  rw [hmean_i] at hR'
  -- Markov's inequality, with `A = {T_i(n) ≥ n / 2}`.
  set A := {h : History k n | (n : ℝ) / 2 ≤ pullCount i h}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const
      ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))
  have m1 : (n : ℝ) / 2 * P.real A ≤ e :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun h ↦ Nat.cast_nonneg _)
      (integrable_pullCount P i) _
  have m2 : (n : ℝ) / 2 * P'.real {h | (n : ℝ) / 2 ≤ (n : ℝ) - pullCount i h} ≤
      ∫ h, ((n : ℝ) - pullCount i h) ∂P' :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun h ↦ sub_nonneg.2 (by exact_mod_cast pullCount_le i h))
      ((integrable_const _).sub (integrable_pullCount P' i)) _
  have m3 : P'.real Aᶜ ≤ P'.real {h | (n : ℝ) / 2 ≤ (n : ℝ) - pullCount i h} :=
    measureReal_mono fun h hh ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, A] at hh ⊢
      linarith
  -- The divergence decomposition: `D(ℙ_{ν,π}, ℙ_{ν',π}) = 𝔼_ν[T_i(n)] KL(P_i, Q)`.
  have hdec := klDiv_canonicalLaw_eq_sum ν ν' π n
  have hK : klDiv P P' = (∫⁻ h, (pullCount i h : ℝ≥0∞) ∂P) * klDiv (ν.law i) Q := by
    rw [hdec.1, sum_eq_single i (fun j _ hj ↦ by
        rw [show ν'.law j = ν.law j from updateArm_law_of_ne ν hj Q, klDiv_self, mul_zero])
      (fun h ↦ absurd (mem_univ i) h), hdec.2 i, show ν'.law i = Q from updateArm_law_self ν i Q]
  have hT : ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) ?_
    calc ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂P ≤ ∫⁻ _, (n : ℝ≥0∞) ∂P :=
          lintegral_mono fun h ↦ by exact_mod_cast pullCount_le i h
      _ = n := by simp
  have he : e = (∫⁻ h, (pullCount i h : ℝ≥0∞) ∂P).toReal := by
    change ∫ h, (pullCount i h : ℝ) ∂P = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun h ↦ Nat.cast_nonneg _)
      (integrable_pullCount P i).aestronglyMeasurable]
    simp_rw [ENNReal.ofReal_natCast]
  have hKfin : klDiv P P' ≠ ∞ := by
    rw [hK]
    exact ENNReal.mul_ne_top hT hD
  have hKreal : (klDiv P P').toReal = e * d := by
    rw [hK, ENNReal.toReal_mul, ← he]
  -- The Bretagnolle–Huber inequality, with the real exponential.
  have hBH := inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl P P' hA
  rw [← EReal.coe_ennreal_toReal hKfin, ← EReal.coe_neg, EReal.exp_coe, hKreal] at hBH
  have hBH' : 2⁻¹ * Real.exp (-(e * d)) ≤ P.real A + P'.real Aᶜ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      hBH
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_inv,
      ENNReal.toReal_ofNat] at this
  -- Conclusion.
  have hn : (0 : ℝ) ≤ n / 2 := by positivity
  have hm1 : m ≤ Δ := min_le_left _ _
  have hm2 : m ≤ (∫ x, x ∂Q) - ν.maxMean := min_le_right _ _
  have hm0 : 0 ≤ m := le_min hΔ (by linarith)
  have hPA : 0 ≤ P.real A := measureReal_nonneg
  have hPA' : 0 ≤ P'.real Aᶜ := measureReal_nonneg
  calc (n : ℝ) / 4 * m * Real.exp (-(e * d))
      = (n : ℝ) / 2 * m * (2⁻¹ * Real.exp (-(e * d))) := by ring
    _ ≤ (n : ℝ) / 2 * m * (P.real A + P'.real Aᶜ) :=
        mul_le_mul_of_nonneg_left hBH' (mul_nonneg hn hm0)
    _ = m * ((n : ℝ) / 2 * P.real A) + m * ((n : ℝ) / 2 * P'.real Aᶜ) := by ring
    _ ≤ Δ * ((n : ℝ) / 2 * P.real A) +
          ((∫ x, x ∂Q) - ν.maxMean) * ((n : ℝ) / 2 * P'.real Aᶜ) :=
        add_le_add (mul_le_mul_of_nonneg_right hm1 (mul_nonneg hn hPA))
          (mul_le_mul_of_nonneg_right hm2 (mul_nonneg hn hPA'))
    _ ≤ Δ * e + ((∫ x, x ∂Q) - ν.maxMean) * ∫ h, ((n : ℝ) - pullCount i h) ∂P' :=
        add_le_add (mul_le_mul_of_nonneg_left m1 hΔ)
          (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left m3 hn).trans m2)
            (by linarith))
    _ ≤ regret ν π n + regret ν' π n := add_le_add hR hR'

/- From the key inequality `(n / 4) m exp (-e_n d) ≤ r_n` and `r_n = o(n ^ p)` for every
`p > 0`: for every `c < 1 / d`, eventually `c log n ≤ e_n`. -/
private theorem eventually_mul_log_le {e r : ℕ → ℝ} {m d : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hkey : ∀ n : ℕ, (n : ℝ) / 4 * m * Real.exp (-(e n * d)) ≤ r n)
    (hr : ∀ p : ℝ, 0 < p → r =o[atTop] fun n ↦ (n : ℝ) ^ p) {c : ℝ} (hc : c * d < 1) :
    ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ e n := by
  set p := (1 - c * d) / 2 with hp
  have hp0 : 0 < p := by linarith
  have h1 := (hr p hp0).bound one_pos
  have hlogT : Tendsto (fun n : ℕ ↦ p * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hp0
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log (4 / m) ≤ p * Real.log n := hlogT.eventually_ge_atTop _
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n h1 h2 hn1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : 0 < (n : ℝ) := by linarith
  have hr' : r n ≤ (n : ℝ) ^ p := by
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hnp.le _), Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have hk := (hkey n).trans hr'
  have hpos : 0 < (n : ℝ) / 4 * m * Real.exp (-(e n * d)) := by positivity
  have hlog := Real.log_le_log hpos hk
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) hm.ne', Real.log_div hnp.ne' (by norm_num),
    Real.log_rpow hnp] at hlog
  rw [Real.log_div (by norm_num) hm.ne'] at h2
  have h2p : 2 * (p * Real.log n) = Real.log n - c * d * Real.log n := by
    rw [hp]
    ring
  have hcd : c * d * Real.log n ≤ e n * d := by linarith
  exact le_of_mul_le_mul_right (by linarith) hd

/- Superadditivity of the lower limit in `[0, ∞]`, for a finite sum. -/
private theorem sum_liminf_le_liminf_sum {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, liminf (u i) atTop ≤ liminf (fun n ↦ ∑ i ∈ s, u i n) atTop := by
  simp_rw [liminf_eq_iSup_iInf_of_nat]
  refine (le_of_eq (ENNReal.finsetSum_iSup_of_monotone
    (f := fun i N ↦ ⨅ n, ⨅ (_ : n ≥ N), u i n) fun i a b hab ↦
      iInf_mono fun n ↦ iInf_mono' fun hn ↦ ⟨hab.trans hn, le_rfl⟩)).trans ?_
  exact iSup_mono fun N ↦ le_iInf₂ fun n hn ↦ sum_le_sum fun i _ ↦ iInf₂_le n hn

/- `d_inf` for the unit-variance Gaussians: for `μ ≤ μstar`, the infimum of
`KL(N(μ, 1), N(μ', 1)) = (μ - μ') ^ 2 / 2` over `μ' > μstar` is `(μstar - μ) ^ 2 / 2`. -/
theorem dInf_gaussianReal {μ μstar : ℝ} (h : μ ≤ μstar) :
    dInf (gaussianReal μ 1) μstar (Set.range fun m : ℝ ↦ gaussianReal m 1) =
      ENNReal.ofReal ((μstar - μ) ^ 2 / 2) := by
  unfold dInf
  rw [iInf_range]
  simp_rw [integral_id_gaussianReal,
    MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal μ _ 1 1 one_pos one_pos,
    NNReal.coe_one,
    MathlibExt.InformationTheory.ScalarGaussianKL.scalarGaussianKLReal_same_variance μ _ 1
      one_ne_zero, mul_one]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (le_iInf₂ fun m hm ↦ ENNReal.ofReal_le_ofReal (by nlinarith))
  set Δ := μstar - μ
  have hΔ : 0 ≤ Δ := sub_nonneg.2 h
  have hε' : (0 : ℝ) < ε := hε
  set δ := min 1 ((ε : ℝ) / (2 * Δ + 1))
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε' (by linarith))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (2 * Δ + 1) ≤ ε := by
    have := min_le_right 1 ((ε : ℝ) / (2 * Δ + 1))
    rwa [le_div_iff₀ (by linarith)] at this
  refine (iInf₂_le (μstar + δ) (by linarith)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) hε'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (μ - (μstar + δ)) ^ 2 = Δ ^ 2 + δ * (2 * Δ + δ) := by ring
  rw [this]
  nlinarith

/-- **Lai-Robbins asymptotic lower bound.** Let
$\mathcal{E} = \mathcal{M}_1 \times \dots \times \mathcal{M}_k$ be a class of $k$-armed
stochastic bandits whose arm distributions have finite means. A policy is consistent over
$\mathcal{E}$ if $R_n(\nu) = o(n^p)$ for every $\nu \in \mathcal{E}$ and every $p > 0$. For
$P \in \mathcal{M}_i$ and $\mu^*$ define
$d_{\inf}(P, \mu^*, \mathcal{M}_i) =
\inf\{\mathrm{KL}(P, P') : P' \in \mathcal{M}_i,\ \mu(P') > \mu^*\}$,
with $\inf \emptyset = \infty$. For every consistent policy, every $\nu \in \mathcal{E}$ and every
suboptimal arm $i$ (gap $\Delta_i > 0$),
$\liminf_{n \to \infty} \mathbb{E}[T_i(n)] / \log n \ge 1 / d_{\inf}(P_i, \mu^*, \mathcal{M}_i)$
(with $1/\infty = 0$ and $1/0 = \infty$), and hence
$\liminf_{n \to \infty} R_n / \log n \ge
\sum_{i : \Delta_i > 0} \Delta_i / d_{\inf}(P_i, \mu^*, \mathcal{M}_i)$.
For the class of Gaussian arms with unit variance, $d_{\inf} = \Delta_i^2/2$ and the bound becomes
$\sum_{i : \Delta_i > 0} 2/\Delta_i$.

In Lean, the class is given by the sets `ℳ i` of probability measures on `ℝ` (`hℳ`), `ℰ` is the
set of the bandits `ν` with `ν.law i ∈ ℳ i` for every `i`, and every bandit of `ℰ` has finite
means (`hℰ`, `HasFiniteMeans`). Consistency is `IsConsistent ℳ π`, with `R_n(ν) = regret ν π n`
and the little-o of `Asymptotics`; `d_inf(P_i, μ*, ℳ_i)` is the infimum in `[0, ∞]` written out
with `klDiv`, with `μ(P') = ∫ x dP'(x)`, `μ* = ν.maxMean` and
`Δ_i = ν.maxMean - ν.mean i`; `𝔼[T_i(n)]` is the expected pull count `∫⁻ T_i(n) dℙ_{ν,π}` under
the canonical bandit model. The lower limits are taken in `[0, ∞]` (`ℝ≥0∞`): the inverse of
`ℝ≥0∞` has `1/∞ = 0` and `1/0 = ∞`, `R_n / log n` is `ENNReal.ofReal R_n / ENNReal.ofReal (log n)`,
where `R_n ≥ 0` (`regret_nonneg`), and the rounds `n ≤ 1`, where `log n = 0`, do not change the
lower limits. The Gaussian clause is the case where every `ℳ i` is the set of the laws
`N(μ, 1)`, `μ ∈ ℝ` (`gaussianReal μ 1`). Arms are counted from `0`. -/
theorem IsConsistent.le_liminf_div_log [NeZero k] {ℳ : Fin k → Set (Measure ℝ)}
    (hℳ : ∀ i, ∀ P ∈ ℳ i, IsProbabilityMeasure P)
    (hℰ : ∀ ν : StochasticBandit k, (∀ i, ν.law i ∈ ℳ i) → ν.HasFiniteMeans)
    {π : Policy k} (hπ : IsConsistent ℳ π) {ν : StochasticBandit k} (hν : ∀ i, ν.law i ∈ ℳ i) :
    (∀ i, ν.mean i < ν.maxMean →
      (⨅ P' ∈ ℳ i, ⨅ (_ : ν.maxMean < ∫ x, x ∂P'), klDiv (ν.law i) P')⁻¹ ≤
        liminf (fun n : ℕ ↦ (∫⁻ h, (pullCount i h : ℝ≥0∞) ∂canonicalLaw ν π n) /
          ENNReal.ofReal (Real.log n)) atTop) ∧
    ∑ i ∈ univ.filter (fun i ↦ ν.mean i < ν.maxMean),
        ENNReal.ofReal (ν.maxMean - ν.mean i) /
          (⨅ P' ∈ ℳ i, ⨅ (_ : ν.maxMean < ∫ x, x ∂P'), klDiv (ν.law i) P') ≤
      liminf (fun n : ℕ ↦ ENNReal.ofReal (regret ν π n) / ENNReal.ofReal (Real.log n)) atTop ∧
    ((∀ i, ℳ i = Set.range fun μ : ℝ ↦ gaussianReal μ 1) →
      (∀ i, ⨅ P' ∈ ℳ i, ⨅ (_ : ν.maxMean < ∫ x, x ∂P'), klDiv (ν.law i) P' =
        ENNReal.ofReal ((ν.maxMean - ν.mean i) ^ 2 / 2)) ∧
      ∑ i ∈ univ.filter (fun i ↦ ν.mean i < ν.maxMean),
          ENNReal.ofReal (2 / (ν.maxMean - ν.mean i)) ≤
        liminf (fun n : ℕ ↦ ENNReal.ofReal (regret ν π n) / ENNReal.ofReal (Real.log n))
          atTop) := by
  have hfin : ν.HasFiniteMeans := hℰ ν hν
  -- The bound on the pull counts.
  have hT : ∀ i, ν.mean i < ν.maxMean →
      (dInf (ν.law i) ν.maxMean (ℳ i))⁻¹ ≤
        liminf (fun n : ℕ ↦ (∫⁻ h, (pullCount i h : ℝ≥0∞) ∂canonicalLaw ν π n) /
          ENNReal.ofReal (Real.log n)) atTop := by
    intro i hi
    rw [ENNReal.inv_le_iff_inv_le]
    refine le_iInf₂ fun Q hQ ↦ le_iInf fun hμ ↦ ?_
    rw [← ENNReal.inv_le_iff_inv_le]
    have hQp := hℳ i Q hQ
    by_cases hD : klDiv (ν.law i) Q = ∞
    · simp [hD]
    have hD0 : klDiv (ν.law i) Q ≠ 0 := by
      intro h0
      rw [klDiv_eq_zero_iff] at h0
      have : ν.mean i = ∫ x, x ∂Q := by rw [StochasticBandit.mean, h0]
      linarith
    set d := (klDiv (ν.law i) Q).toReal
    have hd : 0 < d := ENNReal.toReal_pos hD0 hD
    have hDd : klDiv (ν.law i) Q = ENNReal.ofReal d := (ENNReal.ofReal_toReal hD).symm
    rw [hDd, ← ENNReal.ofReal_inv_of_pos hd]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hc_top : c ≠ ∞ := ne_top_of_lt hc
    have hc' : c.toReal * d < 1 := by
      have := (ENNReal.toReal_lt_toReal hc_top ENNReal.ofReal_ne_top).2 hc
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 hd.le)] at this
      have := mul_lt_mul_of_pos_right this hd
      rwa [inv_mul_cancel₀ hd.ne'] at this
    -- The bandit `ν'` with arm `i` replaced by `Q`.
    set ν' := ν.updateArm i Q
    have hν' : ∀ j, ν'.law j ∈ ℳ j := fun j ↦ by
      by_cases h : j = i
      · subst h
        rw [show ν'.law j = Q from updateArm_law_self ν j Q]
        exact hQ
      · rw [show ν'.law j = ν.law j from updateArm_law_of_ne ν h Q]
        exact hν j
    have hQi : Integrable (fun x : ℝ ↦ x) Q := by
      have := hℰ ν' hν' i
      rwa [show ν'.law i = Q from updateArm_law_self ν i Q] at this
    set m := min (ν.maxMean - ν.mean i) ((∫ x, x ∂Q) - ν.maxMean)
    have hm : 0 < m := lt_min (by linarith) (by linarith)
    have hev := eventually_mul_log_le (e := fun n ↦ ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n)
      (r := fun n ↦ regret ν π n + regret ν' π n) hm hd (key ν hfin π i Q hQi hμ hD)
      (fun p hp ↦ (hπ ν hν p hp).add (hπ ν' hν' p hp)) hc'
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev, eventually_ge_atTop 2] with n hn hn2
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
    have hint : ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂canonicalLaw ν π n =
        ENNReal.ofReal (∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν π n) := by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_pullCount _ i)
        (ae_of_all _ fun h ↦ Nat.cast_nonneg _)]
      simp_rw [ENNReal.ofReal_natCast]
    rw [hint, ← ENNReal.ofReal_div_of_pos hlog, ← ENNReal.ofReal_toReal hc_top]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hlog).2 hn)
  -- The bound on the regret.
  have hR : ∑ i ∈ univ.filter (fun i ↦ ν.mean i < ν.maxMean),
          ENNReal.ofReal (ν.maxMean - ν.mean i) / dInf (ν.law i) ν.maxMean (ℳ i) ≤
        liminf (fun n : ℕ ↦ ENNReal.ofReal (regret ν π n) / ENNReal.ofReal (Real.log n))
          atTop := by
    set S := univ.filter (fun i ↦ ν.mean i < ν.maxMean)
    set f := fun (i : Fin k) (n : ℕ) ↦
      ENNReal.ofReal (ν.maxMean - ν.mean i) *
        ((∫⁻ h, (pullCount i h : ℝ≥0∞) ∂canonicalLaw ν π n) / ENNReal.ofReal (Real.log n))
    calc ∑ i ∈ S, ENNReal.ofReal (ν.maxMean - ν.mean i) / dInf (ν.law i) ν.maxMean (ℳ i)
        ≤ ∑ i ∈ S, liminf (f i) atTop := sum_le_sum fun i hi ↦ by
          rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, div_eq_mul_inv]
          gcongr
          exact hT i (mem_filter.1 hi).2
      _ ≤ liminf (fun n ↦ ∑ i ∈ S, f i n) atTop := sum_liminf_le_liminf_sum S f
      _ ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (regret ν π n) / ENNReal.ofReal (Real.log n))
            atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          simp only [f, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
          gcongr
          rw [regret_eq_sum_sub_mul_integral_pullCount ν π hfin n,
            ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg
              (sub_nonneg.2 (ν.mean_le_maxMean j)) (integral_nonneg fun h ↦ Nat.cast_nonneg _)]
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by simp).trans
            (sum_le_sum fun j _ ↦ ?_)
          rw [ENNReal.ofReal_mul (sub_nonneg.2 (ν.mean_le_maxMean j)),
            ofReal_integral_eq_lintegral_ofReal (integrable_pullCount _ j)
              (ae_of_all _ fun h ↦ Nat.cast_nonneg _)]
          simp_rw [ENNReal.ofReal_natCast]
          exact le_rfl
  refine ⟨hT, hR, fun hG ↦ ?_⟩
  -- The Gaussian clause.
  have hdG : ∀ i, dInf (ν.law i) ν.maxMean (ℳ i) =
      ENNReal.ofReal ((ν.maxMean - ν.mean i) ^ 2 / 2) := by
    intro i
    obtain ⟨μ, hμ⟩ : ν.law i ∈ Set.range fun μ : ℝ ↦ gaussianReal μ 1 := hG i ▸ hν i
    have hmean : ν.mean i = μ := by
      rw [StochasticBandit.mean, ← hμ, integral_id_gaussianReal]
    rw [hG i, ← hμ, hmean, dInf_gaussianReal (hmean ▸ ν.mean_le_maxMean i)]
  refine ⟨hdG, (le_of_eq (sum_congr rfl fun i hi ↦ ?_)).trans hR⟩
  have hΔ : 0 < ν.maxMean - ν.mean i := sub_pos.2 (mem_filter.1 hi).2
  rw [hdG i, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

end Cslib.MachineLearning.Bandit
