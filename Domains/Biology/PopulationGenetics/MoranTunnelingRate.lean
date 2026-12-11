/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Moran
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Tunneling rate in the Moran process

This module defines the continuous-time Moran lineage and its mutation survival probability.

## Main results

* `WantedExt.Biology.MoranTunnelingRateWanted.moranRateMatrix` and
  `WantedExt.Biology.MoranTunnelingRateWanted.moranRateMatrix_isRateMatrix` give the generator.
* `WantedExt.Biology.MoranTunnelingRateWanted.MoranNoise` gives the driving sample space.
* `WantedExt.Biology.MoranTunnelingRateWanted.occupationTime`,
  `WantedExt.Biology.MoranTunnelingRateWanted.noSuccessfulMutation`, and
  `WantedExt.Biology.MoranTunnelingRateWanted.zeroAbsorption` define occupation, survival,
  and absorption at zero.
* `WantedExt.Biology.MoranTunnelingRateWanted.moran_tunneling_rate` states the tunneling
  identity, strict positivity, boundary values, and interior backward equation for
  `N ≥ 2`, `0 < r ≤ 1`, `a > 1`, and positive mutation rates.

The bound `r ≤ 1` restricts the statement to the source's neutral or deleterious intermediate.
The proof does not require this upper bound: the conclusions hold for every `r > 0`,
with the other hypotheses unchanged.

## References

Y. Iwasa, F. Michor and M. A. Nowak, "Stochastic tunnels in evolutionary
dynamics", Genetics 166 (2004), 1571–1579, pp. 1573–1574, equations (4) and (7),
https://doi.org/10.1534/genetics.166.3.1571.
-/

@[expose] public section

namespace WantedExt.Biology.MoranTunnelingRateWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Moran
open scoped ENNReal NNReal

/-- The continuous-time Moran generator `N (M - I)`, where `M` is the existing discrete
Moran transition matrix. Its upward and downward rates are respectively
`(N - i) * i * r / (i * r + N - i)` and `i * (N - i) / (i * r + N - i)`;
`0` and `N` absorb. -/
noncomputable def moranRateMatrix (N : ℕ) (r : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => (N : ℝ) * (moranProb r N i j - if i = j then 1 else 0)

/-- Positive intermediate fitness makes the continuous-time Moran generator a rate matrix. -/
theorem moranRateMatrix_isRateMatrix (N : ℕ) (r : ℝ) (hr : 0 < r) :
    IsRateMatrix (moranRateMatrix N r) where
  nonneg_of_ne := by
    intro i j hij
    rw [moranRateMatrix, ite_eq_right hij, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg N) ((moranMatrix N hr).nonneg i j)
  sum_row := by
    intro i
    have hunfold : ∀ j, moranRateMatrix N r i j
        = ↑N * (moranProb r N i j - (if i = j then 1 else 0)) := fun j => rfl
    have hsum : ∑ j, moranRateMatrix N r i j
        = ∑ j, ↑N * (moranProb r N i j - (if i = j then 1 else 0)) :=
      Finset.sum_congr rfl (fun j _ => hunfold j)
    rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hrow : ∑ j, moranProb r N i j = 1 := (moranMatrix N hr).row_sum i
    rw [hrow]
    have hite : ∑ j, (if i = j then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => (1 : ℝ)),
        ite_eq_left (Finset.mem_univ i)]
    rw [hite, sub_self, mul_zero]

/-- The sample space `ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ` of the inputs driving a Moran lineage: a
sequence of steps, each pairing a jump map of the states `{0, …, N}` with a real clock value. The
type carries no probability law. -/
abbrev MoranNoise (N : ℕ) := ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ

/-- Total mutant occupation over nonnegative time, retaining infinity for divergent paths. -/
noncomputable def occupationTime (N : ℕ) (r : ℝ) (i : Fin (N + 1))
    (ω : MoranNoise N) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Set.Ici 0,
    ((ctmcPath (moranRateMatrix N r) i ω t.toNNReal).val : ℝ≥0∞)

/-- The quantity `P` of Iwasa, Michor and Nowak (2004), equation (2), for the Moran lineage started
at `i` and driven by `ω`: `exp(-r u₂ ρ(a) T)`, where `T = occupationTime N r i ω` and
`ρ(a) = moranFixation a N 1`, and `0` when `T` is infinite. For `a > 1`, `moranFixation a N 1` is
`(1 - 1 / a) / (1 - 1 / a ^ N)`. -/
noncomputable def noSuccessfulMutation (N : ℕ) (r a u₂ : ℝ) (i : Fin (N + 1))
    (ω : MoranNoise N) : ℝ :=
  if occupationTime N r i ω = ∞ then 0
  else Real.exp (-r * u₂ * moranFixation a N 1 * (occupationTime N r i ω).toReal)

/-- Absorption at zero, expressed as a finite hitting time of the absorbing state. -/
noncomputable def zeroAbsorption (N : ℕ) (r : ℝ) (i : Fin (N + 1)) : Set (MoranNoise N) :=
  {ω | ctmcHittingTime (moranRateMatrix N r) i {0} ω < ∞}

private lemma measurable_occupationTime (N : ℕ) (r : ℝ) (i : Fin (N + 1)) :
    Measurable (occupationTime N r i) := by
  have hpath : Measurable fun p : ℝ × MoranNoise N =>
      ctmcPath (moranRateMatrix N r) i p.2 p.1.toNNReal :=
    (measurable_ctmcPath_uncurry i).comp
      ((measurable_fst.real_toNNReal).prodMk measurable_snd)
  have hval : Measurable fun j : Fin (N + 1) => (j.val : ℝ≥0∞) :=
    measurable_of_countable _
  exact (hval.comp hpath).lintegral_prod_left'

private lemma measurable_noSuccessfulMutation (N : ℕ) (r a u₂ : ℝ)
    (i : Fin (N + 1)) : Measurable (noSuccessfulMutation N r a u₂ i) := by
  unfold noSuccessfulMutation
  exact Measurable.ite ((measurable_occupationTime N r i) (measurableSet_singleton ∞))
    measurable_const
    ((measurable_const.mul (measurable_occupationTime N r i).ennreal_toReal).exp)

private lemma fixation_pos (N : ℕ) (a : ℝ) (hN : 2 ≤ N) (ha : 1 < a) :
    0 < moranFixation a N 1 := by
  have h := one_sub_inv_pow_le_moranFixation ha (by omega : N ≠ 0) 1
  rw [pow_one] at h
  exact lt_of_lt_of_le (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)) h

private lemma noSuccessfulMutation_nonneg (N : ℕ) (r a u₂ : ℝ)
    (i : Fin (N + 1)) (ω : MoranNoise N) :
    0 ≤ noSuccessfulMutation N r a u₂ i ω := by
  unfold noSuccessfulMutation
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma noSuccessfulMutation_le_one (N : ℕ) (r a u₂ : ℝ)
    (hN : 2 ≤ N) (hr : 0 < r) (ha : 1 < a) (hu₂ : 0 < u₂)
    (i : Fin (N + 1)) (ω : MoranNoise N) :
    noSuccessfulMutation N r a u₂ i ω ≤ 1 := by
  unfold noSuccessfulMutation
  split_ifs
  · exact zero_le_one
  · apply Real.exp_le_one_iff.mpr
    have hc : 0 < r * u₂ * moranFixation a N 1 :=
      mul_pos (mul_pos hr hu₂) (fixation_pos N a hN ha)
    nlinarith [(ENNReal.toReal_nonneg : 0 ≤ (occupationTime N r i ω).toReal)]

private lemma integrable_noSuccessfulMutation (N : ℕ) (r a u₂ : ℝ)
    (hN : 2 ≤ N) (hr : 0 < r) (ha : 1 < a) (hu₂ : 0 < u₂)
    (i : Fin (N + 1)) :
    Integrable (noSuccessfulMutation N r a u₂ i)
      (ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)) := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_noSuccessfulMutation N r a u₂ i).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (noSuccessfulMutation_nonneg N r a u₂ i ω)]
    exact noSuccessfulMutation_le_one N r a u₂ hN hr ha hu₂ i ω

private lemma path_absorbing (N : ℕ) (r : ℝ) (i : Fin (N + 1))
    (hi : moranRateMatrix N r i i = 0) (ω : MoranNoise N) (t : ℝ≥0) :
    ctmcPath (moranRateMatrix N r) i ω t = i := by
  rw [ctmcPath_eq_ite]
  have hhold : ctmcHoldingTime (moranRateMatrix N r) i ω 0 = ∞ := by
    simp [ctmcHoldingTime, ctmcJumpChain, hi]
  rw [hhold, ite_eq_left ENNReal.coe_lt_top]

private lemma rate_zero (N : ℕ) (r : ℝ) : moranRateMatrix N r 0 0 = 0 := by
  simp [moranRateMatrix, moranProb, moranUp, moranDown]

private lemma rate_last (N : ℕ) (r : ℝ) :
    moranRateMatrix N r (Fin.last N) (Fin.last N) = 0 := by
  simp [moranRateMatrix, moranProb, moranUp, moranDown]

private lemma occupationTime_zero (N : ℕ) (r : ℝ) (ω : MoranNoise N) :
    occupationTime N r 0 ω = 0 := by
  simp [occupationTime, path_absorbing N r 0 (rate_zero N r) ω]

private lemma occupationTime_last (N : ℕ) (r : ℝ) (hN : 2 ≤ N) (ω : MoranNoise N) :
    occupationTime N r (Fin.last N) ω = ∞ := by
  have hpos : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [occupationTime, path_absorbing N r (Fin.last N) (rate_last N r) ω, hpos]

private lemma occupationTime_of_not_absorbed (N : ℕ) (r : ℝ) (i : Fin (N + 1))
    (ω : MoranNoise N) (hω : ω ∉ zeroAbsorption N r i) :
    occupationTime N r i ω = ∞ := by
  have hpath (t : ℝ≥0) : ctmcPath (moranRateMatrix N r) i ω t ≠ 0 := by
    intro ht
    apply hω
    change ctmcHittingTime (moranRateMatrix N r) i {0} ω < ∞
    exact lt_of_le_of_lt (iInf₂_le t (by simpa using ht)) ENNReal.coe_lt_top
  apply top_unique
  calc
    ∞ = ∫⁻ _t : ℝ in Set.Ici 0, (1 : ℝ≥0∞) := by simp
    _ ≤ occupationTime N r i ω := by
      apply lintegral_mono
      intro t
      have : 1 ≤ (ctmcPath (moranRateMatrix N r) i ω t.toNNReal).val := by
        have := hpath t.toNNReal
        have hne : (ctmcPath (moranRateMatrix N r) i ω t.toNNReal).val ≠ 0 := by
          exact fun hzero => this (Fin.ext hzero)
        omega
      change (1 : ℝ≥0∞) ≤
        ((ctmcPath (moranRateMatrix N r) i ω t.toNNReal).val : ℝ≥0∞)
      exact_mod_cast this

private lemma noSuccessfulMutation_of_not_absorbed (N : ℕ) (r a u₂ : ℝ)
    (i : Fin (N + 1)) (ω : MoranNoise N) (hω : ω ∉ zeroAbsorption N r i) :
    noSuccessfulMutation N r a u₂ i ω = 0 := by
  simp [noSuccessfulMutation, occupationTime_of_not_absorbed N r i ω hω]

private lemma occupationTime_restart (N : ℕ) (r : ℝ) (i : Fin (N + 1))
    (ω : MoranNoise N) (hfin : ctmcHoldingTime (moranRateMatrix N r) i ω 0 ≠ ∞) :
    occupationTime N r i ω =
      (i.val : ℝ≥0∞) * ctmcHoldingTime (moranRateMatrix N r) i ω 0 +
        occupationTime N r ((ω 0).1 i) (ctmcShift 1 ω) := by
  let S := (ctmcHoldingTime (moranRateMatrix N r) i ω 0).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hcoe : ENNReal.ofReal S = ctmcHoldingTime (moranRateMatrix N r) i ω 0 :=
    ENNReal.ofReal_toReal hfin
  have hsplit : Set.Ici (0 : ℝ) = Set.Ico 0 S ∪ Set.Ici S :=
    (Set.Ico_union_Ici_eq_Ici hS).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) S) (Set.Ici S) := by
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => (not_lt.mpr h₂) h₁.2
  unfold occupationTime
  nth_rw 1 [hsplit]
  rw [lintegral_union measurableSet_Ici hdisj]
  congr 1
  · calc
      ∫⁻ t : ℝ in Set.Ico 0 S,
          ((ctmcPath (moranRateMatrix N r) i ω t.toNNReal).val : ℝ≥0∞) =
          ∫⁻ _t : ℝ in Set.Ico 0 S, (i.val : ℝ≥0∞) := by
        apply setLIntegral_congr_fun measurableSet_Ico
        intro t ht
        dsimp only
        rw [ctmcPath_eq_ite, ite_eq_left]
        rw [← hcoe]
        change ENNReal.ofReal t < ENNReal.ofReal S
        exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ht.1 ht.2) |>.mpr ht.2
      _ = (i.val : ℝ≥0∞) * ctmcHoldingTime (moranRateMatrix N r) i ω 0 := by
        simp [hcoe]
  · rw [← lintegral_indicator measurableSet_Ici,
      ← lintegral_add_right_eq_self _ S, ← lintegral_indicator measurableSet_Ici]
    apply lintegral_congr
    intro t
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (show t + S ∈ Set.Ici S by simpa using ht),
        Set.indicator_of_mem ht]
      have hT : ctmcJumpTime (moranRateMatrix N r) i ω 1 =
          ctmcHoldingTime (moranRateMatrix N r) i ω 0 := by simp [ctmcJumpTime]
      have hpath := ctmcPath_jumpTime_add (Q := moranRateMatrix N r) i ω 1
        (by rwa [hT]) t.toNNReal
      rw [hT] at hpath
      have hnn : (t + S).toNNReal =
          (ctmcHoldingTime (moranRateMatrix N r) i ω 0).toNNReal + t.toNNReal := by
        rw [Real.toNNReal_add ht hS, add_comm]
        congr 1
        simp [S, ENNReal.toReal]
      rw [hnn, hpath]
      rfl
    · rw [Set.indicator_of_notMem (show t + S ∉ Set.Ici S by simpa using ht),
        Set.indicator_of_notMem ht]

private lemma rate_interior_pos (N : ℕ) (r : ℝ) (hr : 0 < r)
    (i : Fin (N + 1)) (hi₀ : 0 < i.val) (hiN : i.val < N) :
    0 < -moranRateMatrix N r i i := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (lt_trans hi₀ hiN)
  have hi : (0 : ℝ) < i.val := by exact_mod_cast hi₀
  have hiN' : (i.val : ℝ) < N := by exact_mod_cast hiN
  have hgap : (0 : ℝ) < N - (i.val : ℝ) := sub_pos.mpr hiN'
  have hdown : 0 < moranDown r N i.val := by
    unfold moranDown
    exact mul_pos (div_pos hgap (add_pos (mul_pos hr hi) hgap)) (div_pos hi hN)
  have hup := moranUp_nonneg hr (Nat.le_of_lt hiN)
  simp only [moranRateMatrix, moranProb, show ¬i.val = i.val + 1 by omega,
    show ¬i.val + 1 = i.val by omega, ite_false, ite_true]
  nlinarith

private lemma noSuccessfulMutation_restart (N : ℕ) (r a u₂ : ℝ)
    (i : Fin (N + 1)) (ω : MoranNoise N)
    (hfin : ctmcHoldingTime (moranRateMatrix N r) i ω 0 ≠ ∞) :
    noSuccessfulMutation N r a u₂ i ω =
      Real.exp (-r * u₂ * moranFixation a N 1 * i.val *
        (ctmcHoldingTime (moranRateMatrix N r) i ω 0).toReal) *
      noSuccessfulMutation N r a u₂ ((ω 0).1 i) (ctmcShift 1 ω) := by
  have hprod : (i.val : ℝ≥0∞) * ctmcHoldingTime (moranRateMatrix N r) i ω 0 ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) hfin
  by_cases ht : occupationTime N r ((ω 0).1 i) (ctmcShift 1 ω) = ∞
  · simp [noSuccessfulMutation, occupationTime_restart N r i ω hfin, ht]
  · have htotal : occupationTime N r i ω ≠ ∞ := by
      rw [occupationTime_restart N r i ω hfin]
      exact ENNReal.add_ne_top.mpr ⟨hprod, ht⟩
    rw [noSuccessfulMutation, ite_eq_right htotal, noSuccessfulMutation, ite_eq_right ht,
      occupationTime_restart N r i ω hfin, ENNReal.toReal_add hprod ht, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast]
    rw [show -r * u₂ * moranFixation a N 1 *
        ((i.val : ℝ) * (ctmcHoldingTime (moranRateMatrix N r) i ω 0).toReal +
          (occupationTime N r ((ω 0).1 i) (ctmcShift 1 ω)).toReal) =
        -r * u₂ * moranFixation a N 1 * i.val *
          (ctmcHoldingTime (moranRateMatrix N r) i ω 0).toReal +
        -r * u₂ * moranFixation a N 1 *
          (occupationTime N r ((ω 0).1 i) (ctmcShift 1 ω)).toReal by ring,
      Real.exp_add]

private lemma integral_exp_ofReal (d q : ℝ) (hd : 0 < d) (hq : 0 < q) :
    (∫ x, Real.exp (-d * (ENNReal.ofReal (x / q)).toReal) ∂expMeasure 1) =
      (1 + d / q)⁻¹ := by
  have hbc : 0 < 1 + d / q := add_pos one_pos (div_pos hd hq)
  have hgamma := integral_pow_mul_exp_neg_mul_gammaMeasure
    (a := 1) (b := 1) (c := d / q) one_pos one_pos hbc 0
  have heq : (∫ x, Real.exp (-d * (ENNReal.ofReal (x / q)).toReal) ∂expMeasure 1) =
      ∫ x, Real.exp (-(d / q * x)) ∂expMeasure 1 := by
    rw [integral_expMeasure_eq_setIntegral one_pos,
      integral_expMeasure_eq_setIntegral one_pos]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [ENNReal.toReal_ofReal (div_pos hx hq).le]
    congr 2
    ring
  rw [heq]
  simpa [expMeasure, Real.rpow_one, one_div] using hgamma

private lemma measurable_renewal_integrand (N : ℕ) (r a u₂ d q : ℝ)
    (i : Fin (N + 1)) :
    Measurable fun p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N =>
      Real.exp (-d * (ENNReal.ofReal (p.1.2 / q)).toReal) *
        noSuccessfulMutation N r a u₂ (p.1.1 i) p.2 := by
  let H := fun x : ℝ => Real.exp (-d * (ENNReal.ofReal (x / q)).toReal)
  have hH : Measurable H :=
    (measurable_const.mul (measurable_id.div_const q).ennreal_ofReal.ennreal_toReal).exp
  have hclock : Measurable fun p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N =>
      p.1.2 := by fun_prop
  have hsurv : Measurable fun p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N =>
      noSuccessfulMutation N r a u₂ (p.1.1 i) p.2 := by
    classical
    have heq (p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N) :
        noSuccessfulMutation N r a u₂ (p.1.1 i) p.2 =
          ∑ j : Fin (N + 1), if p.1.1 i = j then noSuccessfulMutation N r a u₂ j p.2 else 0 := by
      simp
    simp_rw [heq]
    apply Finset.measurable_sum
    intro j _
    have hj : Measurable fun p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N =>
        p.1.1 i := by fun_prop
    exact Measurable.ite (measurableSet_eq_fun hj measurable_const)
      ((measurable_noSuccessfulMutation N r a u₂ j).comp measurable_snd) measurable_const
  change Measurable fun p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N =>
    H p.1.2 * noSuccessfulMutation N r a u₂ (p.1.1 i) p.2
  exact (hH.comp hclock).mul hsurv

private lemma integrable_renewal_integrand (N : ℕ) (r a u₂ d q : ℝ)
    (hN : 2 ≤ N) (hr : 0 < r) (ha : 1 < a) (hu₂ : 0 < u₂) (hd : 0 < d)
    (i : Fin (N + 1)) :
    Integrable (fun p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N =>
      Real.exp (-d * (ENNReal.ofReal (p.1.2 / q)).toReal) *
        noSuccessfulMutation N r a u₂ (p.1.1 i) p.2)
      ((ctmcStepMeasure (moranRateMatrix_isRateMatrix N r hr)).prod
        (ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr))) := by
  let H := fun x : ℝ => Real.exp (-d * (ENNReal.ofReal (x / q)).toReal)
  have hHle (x : ℝ) : H x ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) ENNReal.toReal_nonneg
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_renewal_integrand N r a u₂ d q i).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (noSuccessfulMutation_nonneg N r a u₂ _ _))]
    calc
      H p.1.2 * noSuccessfulMutation N r a u₂ (p.1.1 i) p.2 ≤
          1 * noSuccessfulMutation N r a u₂ (p.1.1 i) p.2 :=
        mul_le_mul_of_nonneg_right (hHle _) (noSuccessfulMutation_nonneg N r a u₂ _ _)
      _ ≤ 1 := by
        rw [one_mul]
        exact noSuccessfulMutation_le_one N r a u₂ hN hr ha hu₂ _ _

private lemma renewal (N : ℕ) (r a u₂ : ℝ) (hN : 2 ≤ N) (hr : 0 < r)
    (ha : 1 < a) (hu₂ : 0 < u₂) (i : Fin (N + 1)) (hi₀ : 0 < i.val) (hiN : i.val < N) :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
    let V := fun j => ∫ ω, noSuccessfulMutation N r a u₂ j ω ∂μ
    V i = (∑ j, ctmcJumpMatrix (moranRateMatrix N r) i j * V j) *
      (1 + r * u₂ * moranFixation a N 1 * i.val / -moranRateMatrix N r i i)⁻¹ := by
  dsimp only
  let hQ := moranRateMatrix_isRateMatrix N r hr
  let μ := ctmcInputMeasure hQ
  let ν := Measure.pi fun j => (hQ.ctmcJumpPMF j).toMeasure
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let V := fun j => ∫ ω, noSuccessfulMutation N r a u₂ j ω ∂μ
  let q := -moranRateMatrix N r i i
  let d := r * u₂ * moranFixation a N 1 * i.val
  have hq : 0 < q := rate_interior_pos N r hr i hi₀ hiN
  have hd : 0 < d := mul_pos (mul_pos (mul_pos hr hu₂) (fixation_pos N a hN ha))
    (by exact_mod_cast hi₀)
  have hqne : moranRateMatrix N r i i ≠ 0 := by dsimp [q] at hq; linarith
  let H := fun x : ℝ => Real.exp (-d * (ENNReal.ofReal (x / q)).toReal)
  let F := fun p : ((Fin (N + 1) → Fin (N + 1)) × ℝ) × MoranNoise N =>
    H p.1.2 * noSuccessfulMutation N r a u₂ (p.1.1 i) p.2
  have hF : Measurable F := measurable_renewal_integrand N r a u₂ d q i
  have hFI : Integrable F ((ctmcStepMeasure hQ).prod μ) :=
    integrable_renewal_integrand N r a u₂ d q hN hr ha hu₂ hd i
  have hmap := hQ.ctmc_map_first
  have hI : (∫ p, F p ∂(ctmcStepMeasure hQ).prod μ) =
      ∫ ω, F (ω 0, ctmcShift 1 ω) ∂μ := by
    rw [← hmap]
    exact integral_map
      ((measurable_pi_apply 0).prodMk
        (Measurable.of_eval fun j => measurable_pi_apply (1 + j))).aemeasurable
      hF.aestronglyMeasurable
  have hVI : V i = ∫ p, F p ∂(ctmcStepMeasure hQ).prod μ := by
    rw [hI]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by
      have hfin : ctmcHoldingTime (moranRateMatrix N r) i ω 0 ≠ ∞ := by
        simp [ctmcHoldingTime, ctmcJumpChain, hqne]
      rw [noSuccessfulMutation_restart N r a u₂ i ω hfin]
      dsimp [F, H, d, q]
      simp only [ctmcHoldingTime, ctmcJumpChain, hqne, ite_false]
      congr 2
      ring
  have hξ : ν.map (fun ξ => ξ i) = (hQ.ctmcJumpPMF i).toMeasure := by
    simpa [ν] using Measure.pi_map_eval (fun j => (hQ.ctmcJumpPMF j).toMeasure) i
  have hVbounded (j : Fin (N + 1)) : ‖V j‖ ≤ 1 := by
    have hpos : 0 ≤ V j := integral_nonneg (noSuccessfulMutation_nonneg N r a u₂ j)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    simpa using integral_mono (integrable_noSuccessfulMutation N r a u₂ hN hr ha hu₂ j)
      (integrable_const (1 : ℝ)) (noSuccessfulMutation_le_one N r a u₂ hN hr ha hu₂ j)
  have hVint : Integrable V (hQ.ctmcJumpPMF i).toMeasure :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable V).aestronglyMeasurable
      (Filter.Eventually.of_forall hVbounded)
  have hsum : (∫ ξ, V (ξ i) ∂ν) = ∑ j, ctmcJumpMatrix (moranRateMatrix N r) i j * V j := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable V).aestronglyMeasurable, hξ, integral_fintype hVint]
    apply Finset.sum_congr rfl
    intro j _
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
    change (ENNReal.ofReal (ctmcJumpMatrix (moranRateMatrix N r) i j)).toReal * V j = _
    rw [ENNReal.toReal_ofReal (hQ.ctmcJumpMatrix_nonneg i j)]
  change V i = (∑ j, ctmcJumpMatrix (moranRateMatrix N r) i j * V j) * (1 + d / q)⁻¹
  rw [hVI, integral_prod F hFI]
  have hinner (p : (Fin (N + 1) → Fin (N + 1)) × ℝ) :
      (∫ ω, F (p, ω) ∂μ) = V (p.1 i) * H p.2 := by
    dsimp only [F]
    rw [integral_const_mul]
    exact mul_comm _ _
  simp_rw [hinner]
  change (∫ p, V (p.1 i) * H p.2 ∂ν.prod (expMeasure 1)) = _
  have hprod := integral_prod_mul (μ := ν) (ν := expMeasure 1) (fun ξ => V (ξ i)) H
  rw [hprod, hsum, integral_exp_ofReal d q hd hq]

private lemma backward (N : ℕ) (r a u₂ : ℝ) (hN : 2 ≤ N) (hr : 0 < r)
    (ha : 1 < a) (hu₂ : 0 < u₂) (i : ℕ) (hi₀ : 0 < i) (hiN : i < N) :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
    let V := fun j => ∫ ω, noSuccessfulMutation N r a u₂ j ω ∂μ
    0 = -r * u₂ * moranFixation a N 1 * V ⟨i, Nat.lt_succ_of_lt hiN⟩ +
      (r * (V ⟨i + 1, Nat.succ_lt_succ hiN⟩ - V ⟨i, Nat.lt_succ_of_lt hiN⟩) +
        (V ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) (Nat.lt_succ_of_lt hiN)⟩ -
          V ⟨i, Nat.lt_succ_of_lt hiN⟩)) *
        ((N : ℝ) - i) / ((i : ℝ) * r + ((N : ℝ) - i)) := by
  dsimp only
  let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
  let V := fun j => ∫ ω, noSuccessfulMutation N r a u₂ j ω ∂μ
  let k : Fin (N + 1) := ⟨i, Nat.lt_succ_of_lt hiN⟩
  let q := -moranRateMatrix N r k k
  let d := r * u₂ * moranFixation a N 1 * i
  have hq : 0 < q := rate_interior_pos N r hr k hi₀ hiN
  have hd : 0 < d := mul_pos (mul_pos (mul_pos hr hu₂) (fixation_pos N a hN ha))
    (by exact_mod_cast hi₀)
  have hqne : moranRateMatrix N r k k ≠ 0 := by dsimp [q] at hq; linarith
  have hjump : (∑ j, ctmcJumpMatrix (moranRateMatrix N r) k j * V j) =
      (∑ j, moranRateMatrix N r k j * V j) / q + V k := by
    have hentry (j : Fin (N + 1)) : ctmcJumpMatrix (moranRateMatrix N r) k j * V j =
        moranRateMatrix N r k j * V j / q + (if k = j then V k else 0) := by
      by_cases hj : k = j
      · subst j
        simp only [ctmcJumpMatrix, hqne, ite_false, ite_true, zero_mul]
        dsimp [q]
        field_simp
        ring
      · simp only [ctmcJumpMatrix, hqne, hj, ite_false, add_zero]
        ring
    rw [Finset.sum_congr rfl (fun j _ => hentry j), Finset.sum_add_distrib,
      ← Finset.sum_div]
    simp
  have hren := renewal N r a u₂ hN hr ha hu₂ k hi₀ hiN
  change V k = (∑ j, ctmcJumpMatrix (moranRateMatrix N r) k j * V j) * (1 + d / q)⁻¹ at hren
  have hden : 1 + d / q ≠ 0 := ne_of_gt (add_pos one_pos (div_pos hd hq))
  have hrel : V k * (1 + d / q) = ∑ j, ctmcJumpMatrix (moranRateMatrix N r) k j * V j :=
    (eq_div_iff hden).mp (by simpa only [div_eq_mul_inv] using hren)
  rw [hjump] at hrel
  field_simp [hq.ne'] at hrel
  have hgen : ∑ j, moranRateMatrix N r k j * V j = d * V k := by nlinarith [hrel]
  have hsumQ : (∑ j, moranRateMatrix N r k j * V j) =
      (N : ℝ) * ((∑ j, moranProb r N k j * V j) - V k) := by
    calc
      (∑ j, moranRateMatrix N r k j * V j) =
          (N : ℝ) * ∑ j, (moranProb r N k j * V j - if k = j then V k else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold moranRateMatrix
        split_ifs with h
        · subst j
          ring
        · ring
      _ = (N : ℝ) * ((∑ j, moranProb r N k j * V j) - V k) := by
        rw [Finset.sum_sub_distrib]
        simp
  let f := fun j : ℕ => if hj : j < N + 1 then V ⟨j, hj⟩ else 0
  have hmodel := sum_moranProb_mul r N k f
  have hf (j : Fin (N + 1)) : f j.val = V j := by
    dsimp only [f]
    rw [dite_eq_left j.isLt]
  simp_rw [hf] at hmodel
  dsimp only [k] at hmodel
  simp only [f, Nat.succ_lt_succ hiN,
    show i - 1 < N + 1 by omega, dite_true] at hmodel
  rw [hsumQ, hmodel] at hgen
  have hi' : (0 : ℝ) < i := by exact_mod_cast hi₀
  have hN' : (0 : ℝ) < N := by exact_mod_cast (lt_trans hi₀ hiN)
  have hiN' : (i : ℝ) < N := by exact_mod_cast hiN
  have hD : 0 < r * (i : ℝ) + ((N : ℝ) - i) :=
    add_pos (mul_pos hr hi') (sub_pos.mpr hiN')
  dsimp only [moranUp, moranDown, k, d] at hgen
  field_simp [hD.ne', hN'.ne'] at hgen
  change 0 = -r * u₂ * moranFixation a N 1 * V k +
    (r * (V ⟨i + 1, Nat.succ_lt_succ hiN⟩ - V k) +
      (V ⟨i - 1, by omega⟩ - V k)) * ((N : ℝ) - i) /
        ((i : ℝ) * r + ((N : ℝ) - i))
  rw [mul_comm (i : ℝ) r]
  field_simp [hD.ne']
  dsimp only [k]
  have hfactor : (i : ℝ) *
      (-r * u₂ * moranFixation a N 1 * V ⟨i, Nat.lt_succ_of_lt hiN⟩ *
          (r * i + ((N : ℝ) - i)) +
        (r * (V ⟨i + 1, Nat.succ_lt_succ hiN⟩ - V ⟨i, Nat.lt_succ_of_lt hiN⟩) +
          (V ⟨i - 1, by omega⟩ - V ⟨i, Nat.lt_succ_of_lt hiN⟩)) * ((N : ℝ) - i)) = 0 := by
    nlinarith [hgen]
  nlinarith [(mul_eq_zero.mp hfactor).resolve_left hi'.ne']

private lemma tunneling_identity (N : ℕ) (r a u₁ u₂ : ℝ)
    (hN : 2 ≤ N) (hr : 0 < r) (ha : 1 < a) (hu₂ : 0 < u₂)
    (i : Fin (N + 1)) :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
    let A := zeroAbsorption N r i
    (N : ℝ) * u₁ * μ.real A * (∫ ω, 1 - noSuccessfulMutation N r a u₂ i ω ∂μ[|A]) =
      (N : ℝ) * u₁ * (μ.real A - ∫ ω, noSuccessfulMutation N r a u₂ i ω ∂μ) := by
  dsimp only
  let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
  let A := zeroAbsorption N r i
  let P := noSuccessfulMutation N r a u₂ i
  have hP : Integrable P μ := integrable_noSuccessfulMutation N r a u₂ hN hr ha hu₂ i
  have hset : ∫ ω in A, P ω ∂μ = ∫ ω, P ω ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (noSuccessfulMutation_of_not_absorbed N r a u₂ i)
  change (N : ℝ) * u₁ * μ.real A * (∫ ω, 1 - P ω ∂μ[|A]) =
    (N : ℝ) * u₁ * (μ.real A - ∫ ω, P ω ∂μ)
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul,
    integral_sub (integrable_const _) hP.integrableOn, integral_const]
  have hmass : (μ.restrict A).real Set.univ = μ.real A := by simp [Measure.real]
  rw [hmass, smul_eq_mul, mul_one, hset, ENNReal.toReal_inv]
  by_cases hA : μ A = 0
  · have hV : ∫ ω, P ω ∂μ = 0 := by
      rw [← hset, Measure.restrict_eq_zero.mpr hA]
      simp
    simp [Measure.real, hA, hV]
  · have hreal : μ.real A ≠ 0 := by
      exact ENNReal.toReal_ne_zero.mpr ⟨hA, measure_ne_top μ A⟩
    change (N : ℝ) * u₁ * μ.real A * ((μ.real A)⁻¹ * (μ.real A - ∫ ω, P ω ∂μ)) = _
    rw [← mul_assoc, mul_inv_cancel_right₀ hreal]

private lemma tunneling_positive (N : ℕ) (r a u₁ u₂ : ℝ)
    (hN : 2 ≤ N) (hr : 0 < r) (ha : 1 < a) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (i : Fin (N + 1)) (hi : i.val = 1) :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
    let A := zeroAbsorption N r i
    0 < (N : ℝ) * u₁ * μ.real A *
      (∫ ω, 1 - noSuccessfulMutation N r a u₂ i ω ∂μ[|A]) := by
  dsimp only
  let hQ := moranRateMatrix_isRateMatrix N r hr
  let μ := ctmcInputMeasure hQ
  let A := zeroAbsorption N r i
  let P := noSuccessfulMutation N r a u₂ i
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hq : 0 < -moranRateMatrix N r i i :=
    rate_interior_pos N r hr i (by omega) (by omega)
  have hqne : moranRateMatrix N r i i ≠ 0 := by linarith
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hdown : 0 < moranRateMatrix N r i 0 := by
    have hgap : (0 : ℝ) < N - 1 := sub_pos.mpr hN'
    simp only [moranRateMatrix, moranProb, Fin.val_zero, hi,
      show ¬(0 : ℕ) = 1 + 1 by decide, ite_false, zero_add, ite_true]
    simp only [show i ≠ 0 by intro h; have := congrArg Fin.val h; simp [hi] at this,
      ite_false, sub_zero]
    unfold moranDown
    simp only [Nat.cast_one, mul_one]
    positivity
  let s : Set (Fin (N + 1) → Fin (N + 1)) := {ξ | ξ i = 0}
  let E : Set (MoranNoise N) := (fun ω => ω 0) ⁻¹' (s ×ˢ Set.Ioi 0)
  have hs : MeasurableSet s := (measurable_pi_apply i) (measurableSet_singleton 0)
  have hexp : expMeasure 1 (Set.Ioi 0) = 1 := by
    have hzero : (expMeasure 1).real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, cdf_expMeasure_eq one_pos]
      norm_num
    have hzero' : expMeasure 1 (Set.Iic 0) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right (measure_ne_top _ _)
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hzero', tsub_zero]
  have hE : 0 < μ E := by
    have hmap : μ.map (fun ω => ω 0) = ctmcStepMeasure hQ :=
      Measure.infinitePi_map_eval _ 0
    have hξ : (Measure.pi fun j => (hQ.ctmcJumpPMF j).toMeasure).map (fun ξ => ξ i) =
        (hQ.ctmcJumpPMF i).toMeasure := by
      simpa using Measure.pi_map_eval (fun j => (hQ.ctmcJumpPMF j).toMeasure) i
    change 0 < μ ((fun ω : MoranNoise N => ω 0) ⁻¹' (s ×ˢ Set.Ioi 0))
    rw [← Measure.map_apply (μ := μ) (f := fun ω : MoranNoise N => ω 0)
      (measurable_pi_apply 0) (hs.prod measurableSet_Ioi),
      hmap, ctmcStepMeasure, Measure.prod_prod, hexp, mul_one]
    change 0 < (Measure.pi fun j => (hQ.ctmcJumpPMF j).toMeasure) ((fun ξ => ξ i) ⁻¹' {0})
    rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0), hξ,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
    change 0 < ENNReal.ofReal (ctmcJumpMatrix (moranRateMatrix N r) i 0)
    rw [ENNReal.ofReal_pos, ctmcJumpMatrix, ite_eq_right hqne,
      ite_eq_right (show i ≠ 0 by intro h; have := congrArg Fin.val h; simp [hi] at this)]
    exact div_pos hdown hq
  have hsub : E ⊆ Function.support (fun ω => 1 - P ω) ∩ A := by
    intro ω hω
    obtain ⟨hjump, hclock⟩ := hω
    change (ω 0).1 i = 0 at hjump
    change 0 < (ω 0).2 at hclock
    have hfin : ctmcHoldingTime (moranRateMatrix N r) i ω 0 ≠ ∞ := by
      simp [ctmcHoldingTime, ctmcJumpChain, hqne]
    have hhold : 0 < (ctmcHoldingTime (moranRateMatrix N r) i ω 0).toReal := by
      simp only [ctmcHoldingTime, ctmcJumpChain, hqne, ite_false]
      rw [ENNReal.toReal_ofReal (div_pos hclock hq).le]
      exact div_pos hclock hq
    have hT : ctmcJumpTime (moranRateMatrix N r) i ω 1 =
        ctmcHoldingTime (moranRateMatrix N r) i ω 0 := by simp [ctmcJumpTime]
    have hpath := ctmcPath_jumpTime_add (Q := moranRateMatrix N r) i ω 1
      (by rwa [hT]) 0
    simp only [hT, add_zero, ctmcJumpChain, hjump] at hpath
    rw [path_absorbing N r 0 (rate_zero N r)] at hpath
    have hA : ω ∈ A := by
      change ctmcHittingTime (moranRateMatrix N r) i {0} ω < ∞
      exact lt_of_le_of_lt (iInf₂_le _ (by simpa using hpath)) ENNReal.coe_lt_top
    have hPlt : P ω < 1 := by
      change noSuccessfulMutation N r a u₂ i ω < 1
      rw [noSuccessfulMutation_restart N r a u₂ i ω hfin, hjump]
      simp only [noSuccessfulMutation, occupationTime_zero, ENNReal.zero_ne_top,
        ite_false, ENNReal.toReal_zero, mul_zero, Real.exp_zero, mul_one, hi, Nat.cast_one]
      apply Real.exp_lt_one_iff.mpr
      have hc := mul_pos (mul_pos hr hu₂) (fixation_pos N a hN ha)
      nlinarith
    exact ⟨by change 1 - P ω ≠ 0; linarith, hA⟩
  have hP : Integrable P μ := integrable_noSuccessfulMutation N r a u₂ hN hr ha hu₂ i
  have hF : 0 < ∫ ω in A, 1 - P ω ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => sub_nonneg.mpr
        (noSuccessfulMutation_le_one N r a u₂ hN hr ha hu₂ i ω))
      ((integrable_const (1 : ℝ)).sub hP).integrableOn).mpr
    exact lt_of_lt_of_le hE (measure_mono hsub)
  have hset : ∫ ω in A, P ω ∂μ = ∫ ω, P ω ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (noSuccessfulMutation_of_not_absorbed N r a u₂ i)
  rw [integral_sub (integrable_const _) hP.integrableOn, setIntegral_one_eq_measureReal,
    hset] at hF
  rw [tunneling_identity N r a u₁ u₂ hN hr ha hu₂ i]
  exact mul_pos (mul_pos (by linarith : (0 : ℝ) < N) hu₁) hF

/-- **Tunneling through a neutral or deleterious intermediate in the Moran process.**
Let `N ≥ 2`, `0 < r ≤ 1`, `a > 1`, and `u₁, u₂ > 0`. Under the continuous-time
Moran law, put `P = noSuccessfulMutation`, `V i = Eᵢ[P]`, and let `A` be absorption
at zero from one intermediate cell. With the conditional law `μ[|A]`, define
`R = N * u₁ * Pr(A) * E₁[1 - P | A]`. Then
`R = N * u₁ * (Pr(A) - V 1)`, `R > 0`, `V 0 = 1`, `V N = 0`, and every
interior state satisfies the displayed backward equation below.

The occupation integral uses Lebesgue measure on `[0,∞)` and retains divergence;
`P = 0` for infinite occupation, including fixation at `N`. The law is constructed
from the existing Moran transitions with the continuous-time factor `N`.
Starting the path at `i` implements conditioning on the deterministic initial state.

Source: Y. Iwasa, F. Michor and M. A. Nowak, "Stochastic tunnels in evolutionary
dynamics", Genetics 166 (2004), 1571–1579, pp. 1573–1574, equations (4) and (7),
https://doi.org/10.1534/genetics.166.3.1571. -/
public theorem moran_tunneling_rate (N : ℕ) (r a u₁ u₂ : ℝ)
    (hN : 2 ≤ N) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 1 < a)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
    let one : Fin (N + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN)⟩
    let A := zeroAbsorption N r one
    let V := fun i : Fin (N + 1) => ∫ ω, noSuccessfulMutation N r a u₂ i ω ∂μ
    let R := (N : ℝ) * u₁ * μ.real A *
      (∫ ω, 1 - noSuccessfulMutation N r a u₂ one ω ∂μ[|A])
    R = (N : ℝ) * u₁ * (μ.real A - V one) ∧
    0 < R ∧
    V 0 = 1 ∧
    V (Fin.last N) = 0 ∧
    ∀ (i : ℕ) (hi₀ : 0 < i) (hiN : i < N),
      0 = -r * u₂ * moranFixation a N 1 * V ⟨i, Nat.lt_succ_of_lt hiN⟩ +
        (r * (V ⟨i + 1, Nat.succ_lt_succ hiN⟩ - V ⟨i, Nat.lt_succ_of_lt hiN⟩) +
          (V ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) (Nat.lt_succ_of_lt hiN)⟩ -
            V ⟨i, Nat.lt_succ_of_lt hiN⟩)) *
          ((N : ℝ) - i) / ((i : ℝ) * r + ((N : ℝ) - i))
    := by
  -- As documented above, `hr₁` restricts the statement to the source's setting; the proof
  -- does not require this upper bound.
  have _ := hr₁
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact tunneling_identity N r a u₁ u₂ hN hr ha hu₂ _
  · exact tunneling_positive N r a u₁ u₂ hN hr ha hu₁ hu₂ _ rfl
  · simp [noSuccessfulMutation, occupationTime_zero]
  · simp [noSuccessfulMutation, occupationTime_last N r hN]
  · exact fun i hi₀ hiN => backward N r a u₂ hN hr ha hu₂ i hi₀ hiN

end WantedExt.Biology.MoranTunnelingRateWanted
