/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.StatisticalMechanics.SpinGlass.GaussianSKHeatBath
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExt.Probability.SherringtonKirkpatrick

local notation "One" => gaussianSKHeatBath 1 (by decide) 1
local notation "Two" => gaussianSKHeatBath 2 (by decide) 1
local notation "TwoHot" => gaussianSKHeatBath 2 (by decide) 0
local notation "J₀" => (fun _ => (0 : ℝ))
local notation "J₁" => (fun _ => (1 : ℝ))

private lemma sum_oneSpin (f : (Fin 1 → Bool) → ℝ) :
    ∑ x, f x = f (fun _ => true) + f (fun _ => false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b => f (fun _ => b)),
    Fintype.sum_bool]
  intro x
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim ..
  subst i
  rfl

-- There is no diagonal Gaussian variable at n = 1: the law is a point mass on the empty tuple.
example : (One).disorderLaw = Measure.dirac J₀ := by
  let : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} :=
    ⟨fun p => (ne_of_lt p.2) (Subsingleton.elim ..)⟩
  rw [gaussianSKHeatBath_disorder_eq_map_standard, Measure.pi_of_empty _ J₀,
    Measure.map_dirac' (by fun_prop)]
  simp

-- With two sites there is exactly one coupling, of variance 1/2, not variance 1 or 1/4.
example : Var[id; (Two).disorderLaw.map (fun J => J ⟨(0, 1), by decide⟩)] = 1 / 2 := by
  rw [gaussianSKHeatBath_disorder_map_eval, variance_id_gaussianReal, NNReal.coe_inv]
  norm_num

-- Client: the standard-disorder scaling theorem gives a marginal of variance 1/4 at n = 4.
example : Var[id; (gaussianSKHeatBath 4 (by decide) 1).disorderLaw.map
    (fun J => J ⟨(0, 1), by decide⟩)] = 1 / 4 := by
  let e : {p : Fin 4 × Fin 4 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  change Var[id; (gaussianSKHeatBath 4 (by decide) 1).disorderLaw.map (fun J => J e)] = _
  rw [gaussianSKHeatBath_disorder_eq_map_standard, Measure.map_map (by fun_prop) (by fun_prop)]
  let μ : Measure ({p : Fin 4 × Fin 4 // p.1 < p.2} → ℝ) :=
    Measure.pi fun _ => gaussianReal 0 1
  have hm : μ.map (Function.eval e) = gaussianReal 0 1 := (measurePreserving_eval _ e).map_eq
  change Var[id; μ.map ((· / Real.sqrt (4 : ℝ)) ∘ Function.eval e)] = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hm, gaussianReal_map_div_const,
    variance_id_gaussianReal]
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    have := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at this ⊢
    exact this
  rw [hs]
  norm_num

-- Client: the temperature-absorption theorem gives variance (-2)^2/2 = 2.
example : Var[id; ((gaussianSKHeatBath 2 (by decide) (-2)).disorderLaw.map
    (fun J e => -2 * J e)).map (fun J => J ⟨(0, 1), by decide⟩)] = 2 := by
  rw [gaussianSKHeatBath_disorder_map_mul]
  let e : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  let v : ℝ≥0 := Real.toNNReal ((-2 : ℝ) ^ 2 / 2)
  let μ : Measure ({p : Fin 2 × Fin 2 // p.1 < p.2} → ℝ) :=
    Measure.pi fun _ => gaussianReal 0 v
  have hm : μ.map (Function.eval e) = gaussianReal 0 v := (measurePreserving_eval _ e).map_eq
  change Var[id; μ.map (Function.eval e)] = 2
  rw [hm, variance_id_gaussianReal]
  dsimp [v]
  norm_num

-- Independent check: start from the standard marginal, divide by √4 = 2, and compare
-- the entire resulting marginal with the model's n = 4 marginal.
example :
    let e : {p : Fin 4 × Fin 4 // p.1 < p.2} := ⟨(0, 1), by decide⟩
    let μ := Measure.pi fun _ : {p : Fin 4 × Fin 4 // p.1 < p.2} => gaussianReal 0 1
    ((μ.map (fun J i => J i / Real.sqrt 4)).map (Function.eval e) = gaussianReal 0 (1 / 4)) ∧
      (gaussianSKHeatBath 4 (by decide) 1).disorderLaw.map (Function.eval e) =
        gaussianReal 0 (1 / 4) := by
  intro e μ
  have hm : μ.map (Function.eval e) = gaussianReal 0 1 := (measurePreserving_eval _ e).map_eq
  constructor
  · rw [Measure.map_map (by fun_prop) (by fun_prop)]
    change μ.map ((· / Real.sqrt 4) ∘ Function.eval e) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hm, gaussianReal_map_div_const]
    have hs : Real.sqrt (4 : ℝ) = 2 := by
      have := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
      norm_num at this ⊢
      exact this
    rw [hs, zero_div]
    congr 1
    ext
    norm_num [NNReal.coe_div]
  · rw [gaussianSKHeatBath_disorder_map_eval]
    norm_num [one_div]

-- Independent check: first project the variance-1/2 Gaussian, then multiply it by -2.
-- The resulting marginal is the centered Gaussian of variance 2.
example : ((gaussianSKHeatBath 2 (by decide) (-2)).disorderLaw.map
    (fun J e => -2 * J e)).map (fun J => J ⟨(0, 1), by decide⟩) = gaussianReal 0 2 := by
  let e : {p : Fin 2 × Fin 2 // p.1 < p.2} := ⟨(0, 1), by decide⟩
  change (((gaussianSKHeatBath 2 (by decide) (-2)).disorderLaw.map
    (fun J i => -2 * J i)).map (Function.eval e)) = _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change Measure.map ((-2 * ·) ∘ Function.eval e) _ = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianSKHeatBath_disorder_map_eval,
    gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  norm_num [NNReal.coe_mul, NNReal.coe_inv]

private def allTrue : Fin 2 → Bool := fun _ => true
private def firstFalse : Fin 2 → Bool := ![false, true]
private def allFalse : Fin 2 → Bool := fun _ => false

-- One positive unit coupling contributes +1 on agreement and -1 on disagreement.
example : (Two).energy J₁ allTrue = 1 ∧ (Two).energy J₁ firstFalse = -1 := by
  constructor <;> rw [gaussianSKHeatBath_energy_eq] <;> simp only [Fin.sum_univ_two] <;>
    norm_num [allTrue, firstFalse, spin_values.1, spin_values.2]

-- Reflect the upper triangle into the lower triangle, without including the site itself.
example : (Two).localField J₁ firstFalse 1 = -1 := by
  rw [gaussianSKHeatBath_localField_eq,
    show (univ : Finset (Fin 2)).erase 1 = {0} by decide, sum_singleton,
    gaussianSKHeatBath_coupling_apply]
  norm_num [firstFalse, spin_values.1]

-- The first spin sees field +1. Flipping it has weight e^-1/(e + e^-1),
-- but an update of the first spin cannot also flip the second.
example : (Two).siteKernel J₁ 0 allTrue firstFalse =
      Real.exp (-1) / (Real.exp 1 + Real.exp (-1)) ∧
    (Two).siteKernel J₁ 0 allTrue allFalse = 0 := by
  have hfield : (Two).localField J₁ allTrue 0 = 1 := by
    rw [gaussianSKHeatBath_localField_eq,
      show (univ : Finset (Fin 2)).erase 0 = {1} by decide, sum_singleton,
      gaussianSKHeatBath_coupling_apply]
    norm_num [allTrue, spin_values.2]
  have hsame : ∀ j : Fin 2, j ≠ 0 → firstFalse j = allTrue j := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  have hdiff : ¬ ∀ j : Fin 2, j ≠ 0 → allFalse j = allTrue j :=
    fun h => Bool.noConfusion (h 1 (by decide))
  constructor
  · rw [gaussianSKHeatBath_siteKernel_apply, ite_eq_left hsame, hfield, Real.cosh_eq]
    simp only [firstFalse, Matrix.cons_val_zero, spin_values.1, one_mul, mul_one]
    ring_nf
  · rw [gaussianSKHeatBath_siteKernel_apply, ite_eq_right hdiff]

-- Even a nonzero realization gives the uniform Gibbs law at inverse temperature zero.
example (x : Fin 2 → Bool) : (TwoHot).gibbs J₁ x = 1 / 4 := by
  rw [gaussianSKHeatBath_gibbs_eq]
  norm_num [Fintype.card_fun]

private lemma field_zero_two (x : Fin 2 → Bool) (i : Fin 2) : (Two).localField J₀ x i = 0 := by
  simp only [gaussianSKHeatBath_localField_eq, gaussianSKHeatBath_coupling_apply]
  apply sum_eq_zero
  intro j _
  split <;> simp

-- When J = 0, one discrete step moves across a specified cube edge with probability 1/4;
-- the generator's off-diagonal entry is 1/2, not 1/4.
example : (Two).discreteKernel J₀ allTrue firstFalse = 1 / 4 ∧
    (Two).generator J₀ allTrue firstFalse = 1 / 2 := by
  have hsame : ∀ j : Fin 2, j ≠ 0 → firstFalse j = allTrue j := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  have hdiff : ¬ ∀ j : Fin 2, j ≠ 1 → firstFalse j = allTrue j :=
    fun h => Bool.noConfusion (h 0 (by decide))
  have hd : (Two).discreteKernel J₀ allTrue firstFalse = 1 / 4 := by
    rw [gaussianSKHeatBath_discreteKernel_apply, Fin.sum_univ_two]
    simp only [gaussianSKHeatBath_siteKernel_apply, ite_eq_left hsame, ite_eq_right hdiff, field_zero_two,
      mul_zero, Real.exp_zero, Real.cosh_zero]
    norm_num
  refine ⟨hd, ?_⟩
  have hne : allTrue ≠ firstFalse := fun h => Bool.noConfusion (congrFun h 0)
  rw [gaussianSKHeatBath_generator_eq, Matrix.smul_apply, Matrix.sub_apply, hd, one_apply_ne hne]
  norm_num

private lemma field_zero_one (J : {p : Fin 1 × Fin 1 // p.1 < p.2} → ℝ)
    (x : Fin 1 → Bool) (i : Fin 1) : (One).localField J x i = 0 := by
  rw [gaussianSKHeatBath_localField_eq]
  apply sum_eq_zero
  intro j hj
  exact ((mem_erase.mp hj).1 (Subsingleton.elim ..)).elim

private lemma one_site (x y : Fin 1 → Bool) : (One).siteKernel J₀ 0 x y = 1 / 2 := by
  rw [gaussianSKHeatBath_siteKernel_apply, ite_eq_left (fun j hj => (hj (Subsingleton.elim ..)).elim),
    field_zero_one]
  simp

private lemma one_gibbs (x : Fin 1 → Bool) : (One).gibbs J₀ x = 1 / 2 := by
  have hz (y : Fin 1 → Bool) : (One).energy J₀ y = 0 := by
    rw [gaussianSKHeatBath_energy_eq]
    simp
  rw [gaussianSKHeatBath_gibbs_eq]
  norm_num [hz, Fintype.card_fun]

private lemma one_tv_diag (x : Fin 1 → Bool) :
    (One).totalVariation J₀ ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ) x) = 1 / 2 := by
  rw [gaussianSKHeatBath_totalVariation_eq, sum_oneSpin]
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ => true) :=
    fun h => Bool.noConfusion (congrFun h 0)
  cases h : x 0
  · have hx : x = fun _ => false := funext fun j => (congrArg x (Subsingleton.elim j 0)).trans h
    subst x
    norm_num [Matrix.one_apply, one_gibbs, hne]
  · have hx : x = fun _ => true := funext fun j => (congrArg x (Subsingleton.elim j 0)).trans h
    subst x
    norm_num [Matrix.one_apply, one_gibbs, Ne.symm hne]

-- Start at a point mass: both time-zero distances are 1/2; starting at Gibbs has distance zero.
example (x : Fin 1 → Bool) :
    (One).totalVariation J₀ (((One).discreteKernel J₀ ^ (0 : ℕ)) x) = 1 / 2 ∧
    (One).totalVariation J₀ (ctmcTransition ((One).generator J₀) 0 x) = 1 / 2 ∧
    (One).totalVariation J₀ ((One).gibbs J₀) = 0 := by
  rw [pow_zero, ctmcTransition_zero, one_tv_diag]
  simp [gaussianSKHeatBath_totalVariation_eq]

-- One independent resample mixes the one-spin model to tolerance 1/4, and zero steps does not.
example : (One).discreteMixingTime J₀ (1 / 4) = 1 := by
  rw [gaussianSKHeatBath_discreteMixingTime_eq]
  have h1 : (1 : ℕ) ∈ {k : ℕ | ∀ x, (One).totalVariation J₀ (((One).discreteKernel J₀ ^ k) x) ≤ 1 / 4} := by
    intro x
    rw [pow_one, gaussianSKHeatBath_totalVariation_eq]
    have h (y : Fin 1 → Bool) : (One).discreteKernel J₀ x y = (One).gibbs J₀ y := by
      rw [gaussianSKHeatBath_discreteKernel_apply, Fintype.sum_unique, one_gibbs]
      simpa using one_site x y
    norm_num [h]
  refine le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.mpr ?_)
  intro hz
  have h := Nat.sInf_mem ⟨1, h1⟩
  rw [hz] at h
  have h0 := h (fun _ => false)
  norm_num [one_tv_diag] at h0

-- At the initial distance itself the cutoff is met, and negative times are excluded.
example : (One).continuousMixingTime J₀ (1 / 2) = 0 := by
  rw [gaussianSKHeatBath_continuousMixingTime_eq]
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0, fun _ ht => ht.1⟩
    · refine ⟨le_rfl, fun x => ?_⟩
      rw [ctmcTransition_zero, one_tv_diag]
  · apply le_csInf
    · exact ⟨0, le_rfl, fun x => by rw [ctmcTransition_zero, one_tv_diag]⟩
    · exact fun _ ht => ht.1

-- Solve the two-state forward equation entrywise. Relative to the uniform Gibbs row,
-- the deviation has derivative equal to its negative and initial value δxy - 1/2.
open scoped Matrix.Norms.Elementwise in
private lemma one_transition_sub (t : ℝ) (x y : Fin 1 → Bool) :
    ctmcTransition ((One).generator J₀) t x y - 1 / 2 =
      Real.exp (-t) * ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ) x y - 1 / 2) := by
  let Q := (One).generator J₀
  let p (u : ℝ) := ctmcTransition Q u x y
  have hQ (a b : Fin 1 → Bool) : Q a b =
      1 / 2 - (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ) a b := by
    change (One).generator J₀ a b = _
    rw [gaussianSKHeatBath_generator_eq, Matrix.smul_apply, Matrix.sub_apply,
      gaussianSKHeatBath_discreteKernel_apply, Fintype.sum_unique]
    norm_num [show (default : Fin 1) = 0 from Subsingleton.elim .., one_site]
  have hD (u : ℝ) : HasDerivAt p (1 / 2 - p u) u := by
    let coord : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 → Bool => ℝ) y).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 → Bool => (Fin 1 → Bool) → ℝ) x)
    have hd := coord.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_ctmcTransition_forward Q u)
    change HasDerivAt p ((ctmcTransition Q u * Q) x y) u at hd
    have hentry : (ctmcTransition Q u * Q) x y = 1 / 2 - p u := by
      rw [Matrix.mul_apply]
      simp only [hQ, mul_sub, sum_sub_distrib, ← sum_mul, Matrix.one_apply, mul_ite,
        mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      rw [(One).generator_rate J₀ |>.sum_ctmcTransition u x, one_mul]
    rwa [hentry] at hd
  let F (u : ℝ) := Real.exp u * (p u - 1 / 2)
  have hF (u : ℝ) : HasDerivAt F 0 u := by
    convert (Real.hasDerivAt_exp u).mul ((hD u).sub_const (1 / 2)) using 1
    ring
  have h := is_const_of_deriv_eq_zero (fun u => (hF u).differentiableAt)
    (fun u => (hF u).deriv) t 0
  change Real.exp t * (p t - 1 / 2) = Real.exp 0 * (ctmcTransition Q 0 x y - 1 / 2) at h
  rw [ctmcTransition_zero, Real.exp_zero, one_mul] at h
  change p t - 1 / 2 = _
  rw [Real.exp_neg, inv_mul_eq_div, eq_div_iff (Real.exp_ne_zero t), mul_comm]
  exact h

-- The worst-start distance is e^(-t)/2, so the times at tolerance 1/4 are exactly [log 2, ∞).
example : (One).continuousMixingTime J₀ (1 / 4) = Real.log 2 := by
  have hTV (t : ℝ) (x : Fin 1 → Bool) :
      (One).totalVariation J₀ (ctmcTransition ((One).generator J₀) t x) = Real.exp (-t) / 2 := by
    rw [gaussianSKHeatBath_totalVariation_eq]
    have habs (y : Fin 1 → Bool) :
        |ctmcTransition ((One).generator J₀) t x y - (One).gibbs J₀ y| = Real.exp (-t) / 2 := by
      rw [one_gibbs, one_transition_sub, abs_mul, abs_of_pos (Real.exp_pos _), Matrix.one_apply]
      split <;> norm_num <;> ring
    simp only [habs, sum_oneSpin]
    ring
  have hcut (t : ℝ) : Real.exp (-t) / 2 ≤ 1 / 4 ↔ Real.log 2 ≤ t := by
    have he : Real.exp (-Real.log 2) / 2 = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    conv_lhs => rw [← he, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    exact neg_le_neg_iff
  rw [gaussianSKHeatBath_continuousMixingTime_eq]
  have hset : {t : ℝ | 0 ≤ t ∧ ∀ x,
      (One).totalVariation J₀ (ctmcTransition ((One).generator J₀) t x) ≤ 1 / 4} =
      Set.Ici (Real.log 2) := by
    ext t
    constructor
    · intro ht
      exact (hcut t).mp (by simpa only [hTV] using ht.2 (fun _ => false))
    · intro ht
      refine ⟨(Real.log_nonneg (by norm_num)).trans ht, fun x => ?_⟩
      rw [hTV, hcut]
      exact ht
  rw [hset, csInf_Ici]

-- A negative tolerance makes both cutoff sets empty; neither convention means infinity.
example : (One).discreteMixingTime J₀ (-1) = 0 ∧ (One).continuousMixingTime J₀ (-1) = 0 := by
  have h (p : (Fin 1 → Bool) → ℝ) : 0 ≤ (One).totalVariation J₀ p := by
    rw [gaussianSKHeatBath_totalVariation_eq]
    positivity
  constructor
  · rw [gaussianSKHeatBath_discreteMixingTime_eq]
    have he : {k : ℕ | ∀ x, (One).totalVariation J₀ (((One).discreteKernel J₀ ^ k) x) ≤ -1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact (not_le_of_gt (by norm_num : (-1 : ℝ) < 0)) ((h _).trans (hk (fun _ => false)))
    rw [he, Nat.sInf_empty]
  · rw [gaussianSKHeatBath_continuousMixingTime_eq]
    have he : {t : ℝ | 0 ≤ t ∧ ∀ x,
        (One).totalVariation J₀ (ctmcTransition ((One).generator J₀) t x) ≤ -1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (not_le_of_gt (by norm_num : (-1 : ℝ) < 0)) ((h _).trans (ht.2 (fun _ => false)))
    rw [he, Real.sInf_empty]

-- Both gaps are one for a single fair resample: the sole conditional variance is
-- the Gibbs variance for every observable, and the indicator of `true` has variance 1/4.
example : (One).discreteGap J₀ = 1 ∧ (One).continuousGap J₀ = 1 := by
  have hv (f : (Fin 1 → Bool) → ℝ) (i : Fin 1) (x : Fin 1 → Bool) :
      (One).conditionalVariance J₀ i f x = FiniteProbability.variance ((One).gibbs J₀) f := by
    rw [gaussianSKHeatBath_conditionalVariance_eq, show i = 0 from Subsingleton.elim i 0]
    congr 1
    funext y
    rw [one_site, one_gibbs]
  have hsum (f : (Fin 1 → Bool) → ℝ) :
      (∑ i, FiniteProbability.expectation ((One).gibbs J₀) ((One).conditionalVariance J₀ i f)) =
        FiniteProbability.variance ((One).gibbs J₀) f := by
    rw [Fintype.sum_unique]
    simp only [show ∀ i, (One).conditionalVariance J₀ i f =
      fun _ => FiniteProbability.variance ((One).gibbs J₀) f from fun i => funext (hv f i)]
    exact FiniteProbability.expectation_const ((One).gibbs_sum J₀) _
  let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 else 0
  have hf : FiniteProbability.variance ((One).gibbs J₀) f = 1 / 4 := by
    rw [FiniteProbability.variance_eq_sub ((One).gibbs_sum J₀)]
    simp only [FiniteProbability.expectation_eq_dotProduct, dotProduct, sum_oneSpin, one_gibbs]
    norm_num [f]
  have hvals : {r : ℝ | ∃ f : (Fin 1 → Bool) → ℝ,
      0 < FiniteProbability.variance ((One).gibbs J₀) f ∧
        r = FiniteProbability.variance ((One).gibbs J₀) f /
          FiniteProbability.variance ((One).gibbs J₀) f} = {1} := by
    ext r
    constructor
    · rintro ⟨g, hg, rfl⟩
      simp [div_self hg.ne']
    · intro hr
      refine ⟨f, by rw [hf]; norm_num, ?_⟩
      simpa [hf] using hr
  constructor
  · rw [gaussianSKHeatBath_discreteGap_eq]
    simp only [Nat.cast_one, div_one, hsum]
    rw [hvals, csInf_singleton]
  · rw [gaussianSKHeatBath_continuousGap_eq]
    simp only [hsum]
    rw [hvals, csInf_singleton]

private def pairSpin (a b : Bool) (i : Fin 2) : Bool := if i = 0 then a else b

private lemma sum_twoSpin (f : (Fin 2 → Bool) → ℝ) :
    ∑ x, f x = ∑ a : Bool, ∑ b : Bool, f (pairSpin a b) := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun ab => pairSpin ab.1 ab.2
      left_inv := fun x => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ab => by cases ab; rfl }
  rw [Fintype.sum_equiv e f (fun ab => f (pairSpin ab.1 ab.2)) (fun x => congrArg f (e.left_inv x).symm),
    Fintype.sum_prod_type]

private lemma two_energy_one (a b : Bool) :
    (Two).energy J₁ (pairSpin a b) = if a = b then 1 else -1 := by
  rw [gaussianSKHeatBath_energy_eq]
  simp only [Fin.sum_univ_two]
  cases a <;> cases b <;> norm_num [pairSpin, spin_values.1, spin_values.2]

private lemma two_field_first (β : ℝ) (a : Bool) :
    (gaussianSKHeatBath 2 (by decide) β).localField J₁ (pairSpin a true) 0 = 1 := by
  rw [gaussianSKHeatBath_localField_eq,
    show (univ : Finset (Fin 2)).erase 0 = {1} by decide, sum_singleton,
    gaussianSKHeatBath_coupling_apply]
  norm_num [pairSpin, spin_values.2]

private lemma two_site_first_one (β : ℝ) (a c : Bool) :
    (gaussianSKHeatBath 2 (by decide) β).siteKernel J₁ 0 (pairSpin a true) (pairSpin c true) =
      Real.exp (β * spin c) / (Real.exp β + Real.exp (-β)) := by
  have hs : ∀ j : Fin 2, j ≠ 0 → pairSpin c true j = pairSpin a true j := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  rw [gaussianSKHeatBath_siteKernel_apply, ite_eq_left hs, two_field_first, mul_one, mul_one,
    Real.cosh_eq]
  simp only [pairSpin, ite_true]
  ring_nf

-- At J₀₁ = 1 and β = 1, the two directed fluxes between ++ and -+ are both
-- 1/(2 (e + e⁻¹)²). Compute from the four Gibbs weights and the two conditional entries.
example :
    (Two).gibbs J₁ (pairSpin true true) * (Two).siteKernel J₁ 0
      (pairSpin true true) (pairSpin false true) = 1 / (2 * (Real.exp 1 + Real.exp (-1)) ^ 2) ∧
    (Two).gibbs J₁ (pairSpin false true) * (Two).siteKernel J₁ 0
      (pairSpin false true) (pairSpin true true) = 1 / (2 * (Real.exp 1 + Real.exp (-1)) ^ 2) := by
  have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hprod' : Real.exp (-1) * Real.exp 1 = 1 := (mul_comm _ _).trans hprod
  have hden : (∑ x, Real.exp (1 * (Two).energy J₁ x)) =
      2 * (Real.exp 1 + Real.exp (-1)) := by
    simp [sum_twoSpin, two_energy_one]
    ring
  constructor
  · rw [gaussianSKHeatBath_gibbs_eq, hden, two_site_first_one]
    simp only [two_energy_one, ite_true, one_mul, spin_values.1, div_mul_div_comm, hprod]
    rw [pow_two, ← mul_assoc]
  · rw [gaussianSKHeatBath_gibbs_eq, hden, two_site_first_one]
    simp only [two_energy_one, ite_eq_right (by decide : false ≠ true), one_mul, spin_values.2,
      div_mul_div_comm, hprod']
    rw [pow_two, ← mul_assoc]

-- Client: the realized scaling theorem transports the following hand values to β = -2.
example :
    (Two).energy ((-2 : ℝ) • J₁) (pairSpin true true) = -2 ∧
    (Two).localField ((-2 : ℝ) • J₁) (pairSpin true true) 0 = -2 ∧
    (Two).siteKernel ((-2 : ℝ) • J₁) 0 (pairSpin true true) (pairSpin false true) =
      Real.exp 2 / (Real.exp (-2) + Real.exp 2) ∧
    (Two).gibbs ((-2 : ℝ) • J₁) (pairSpin true true) =
      Real.exp (-2) / (2 * (Real.exp (-2) + Real.exp 2)) := by
  have h := gaussianSKHeatBath_scale (n := 2) (hn := by decide) (β := 1) J₁ (-2)
  rw [h.1, h.2.1, two_energy_one, two_field_first, h.2.2.2, h.2.2.1]
  norm_num [two_site_first_one, spin_values.1]
  rw [gaussianSKHeatBath_gibbs_eq]
  have hener (x : Fin 2 → Bool) : (gaussianSKHeatBath 2 (by decide) (-2)).energy J₁ x =
      (Two).energy J₁ x := by
    rw [gaussianSKHeatBath_energy_eq, gaussianSKHeatBath_energy_eq]
  simp [hener, two_energy_one, sum_twoSpin]
  ring_nf

-- Independent check of the same realized input, using the energy, field, Gibbs and
-- single-site formulas at β = 1, without transporting through the scaling theorem.
example :
    let J : {p : Fin 2 × Fin 2 // p.1 < p.2} → ℝ := (-2 : ℝ) • J₁
    (Two).energy J (pairSpin true true) = -2 ∧
    (Two).localField J (pairSpin true true) 0 = -2 ∧
    (Two).siteKernel J 0 (pairSpin true true) (pairSpin false true) =
      Real.exp 2 / (Real.exp (-2) + Real.exp 2) ∧
    (Two).gibbs J (pairSpin true true) = Real.exp (-2) / (2 * (Real.exp (-2) + Real.exp 2)) := by
  intro J
  have hE (a b : Bool) : (Two).energy J (pairSpin a b) = if a = b then -2 else 2 := by
    rw [gaussianSKHeatBath_energy_eq]
    simp only [Fin.sum_univ_two]
    cases a <;> cases b <;> norm_num [J, pairSpin, spin_values.1, spin_values.2]
  have hF : (Two).localField J (pairSpin true true) 0 = -2 := by
    rw [gaussianSKHeatBath_localField_eq,
      show (univ : Finset (Fin 2)).erase 0 = {1} by decide, sum_singleton,
      gaussianSKHeatBath_coupling_apply]
    norm_num [J, pairSpin, spin_values.2]
  have hs : ∀ j : Fin 2, j ≠ 0 → pairSpin false true j = pairSpin true true j := by
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · rfl
  refine ⟨by simpa only [ite_true] using hE true true, hF, ?_, ?_⟩
  · rw [gaussianSKHeatBath_siteKernel_apply, ite_eq_left hs, hF, Real.cosh_eq]
    norm_num [pairSpin, spin_values.1]
    ring_nf
  · rw [gaussianSKHeatBath_gibbs_eq]
    simp [hE, sum_twoSpin]
    ring_nf

private lemma two_gibbs_zero (x : Fin 2 → Bool) : (Two).gibbs J₀ x = 1 / 4 := by
  have hz (y : Fin 2 → Bool) : (Two).energy J₀ y = 0 := by
    rw [gaussianSKHeatBath_energy_eq]
    simp
  rw [gaussianSKHeatBath_gibbs_eq]
  norm_num [hz, Fintype.card_fun]

private lemma two_site_first (a b c d : Bool) :
    (Two).siteKernel J₀ 0 (pairSpin a b) (pairSpin c d) = if d = b then 1 / 2 else 0 := by
  have hs : (∀ j : Fin 2, j ≠ 0 → pairSpin c d j = pairSpin a b j) ↔ d = b := by
    refine ⟨fun h => h 1 (by decide), fun h j hj => ?_⟩
    fin_cases j
    · exact (hj rfl).elim
    · exact h
  simp only [gaussianSKHeatBath_siteKernel_apply, hs, field_zero_two]
  split <;> norm_num

private lemma two_site_second (a b c d : Bool) :
    (Two).siteKernel J₀ 1 (pairSpin a b) (pairSpin c d) = if c = a then 1 / 2 else 0 := by
  have hs : (∀ j : Fin 2, j ≠ 1 → pairSpin c d j = pairSpin a b j) ↔ c = a := by
    refine ⟨fun h => h 0 (by decide), fun h j hj => ?_⟩
    fin_cases j
    · exact h
    · exact (hj rfl).elim
  simp only [gaussianSKHeatBath_siteKernel_apply, hs, field_zero_two]
  split <;> norm_num

-- For the uniform two-cube, the sum of the two mean conditional variances
-- exceeds the total variance by (f(++) - f(+-) - f(-+) + f(--))²/16.
private lemma two_variance_diff (f : (Fin 2 → Bool) → ℝ) :
    (∑ i, FiniteProbability.expectation ((Two).gibbs J₀) ((Two).conditionalVariance J₀ i f)) -
        FiniteProbability.variance ((Two).gibbs J₀) f =
      (f (pairSpin true true) - f (pairSpin true false) - f (pairSpin false true) +
        f (pairSpin false false)) ^ 2 / 16 := by
  have hsum (i : Fin 2) (x : Fin 2 → Bool) : ∑ y, (Two).siteKernel J₀ i x y = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.mp ((Two).site_stochastic J₀ i)).2 x
  simp only [Fin.sum_univ_two, gaussianSKHeatBath_conditionalVariance_eq,
    FiniteProbability.variance_eq_sub ((Two).gibbs_sum J₀),
    FiniteProbability.variance_eq_sub (hsum _ _),
    FiniteProbability.expectation_eq_dotProduct, dotProduct, sum_twoSpin, Fintype.sum_bool,
    two_gibbs_zero, two_site_first, two_site_second]
  norm_num
  ring

-- The coordinate indicator realizes the minimum: the gaps are 1/2 per step and 1 per unit time.
example : (Two).discreteGap J₀ = 1 / 2 ∧ (Two).continuousGap J₀ = 1 := by
  let f : (Fin 2 → Bool) → ℝ := fun x => if x 0 then 1 else 0
  have hf : FiniteProbability.variance ((Two).gibbs J₀) f = 1 / 4 := by
    rw [FiniteProbability.variance_eq_sub ((Two).gibbs_sum J₀)]
    norm_num [FiniteProbability.expectation_eq_dotProduct, dotProduct, sum_twoSpin, Fintype.sum_bool,
      two_gibbs_zero, f, pairSpin]
  have heq : (∑ i, FiniteProbability.expectation ((Two).gibbs J₀)
      ((Two).conditionalVariance J₀ i f)) = 1 / 4 := by
    have h := two_variance_diff f
    norm_num [hf, f, pairSpin] at h
    rw [Fin.sum_univ_two]
    simpa only [f, sub_eq_zero] using h
  have hle (g : (Fin 2 → Bool) → ℝ) : FiniteProbability.variance ((Two).gibbs J₀) g ≤
      ∑ i, FiniteProbability.expectation ((Two).gibbs J₀) ((Two).conditionalVariance J₀ i g) :=
    sub_nonneg.mp ((two_variance_diff g).trans_ge (by positivity))
  constructor
  · rw [gaussianSKHeatBath_discreteGap_eq]
    refine le_antisymm (csInf_le ⟨1 / 2, ?_⟩ ⟨f, by rw [hf]; norm_num, by rw [hf, heq]; norm_num⟩)
      (le_csInf ⟨1 / 2, f, by rw [hf]; norm_num, by rw [hf, heq]; norm_num⟩ ?_)
    all_goals
      rintro _ ⟨g, hg, rfl⟩
      apply (le_div_iff₀ hg).mpr
      linarith [hle g]
  · rw [gaussianSKHeatBath_continuousGap_eq]
    refine le_antisymm (csInf_le ⟨1, ?_⟩ ⟨f, by rw [hf]; norm_num, by rw [hf, heq]; norm_num⟩)
      (le_csInf ⟨1, f, by rw [hf]; norm_num, by rw [hf, heq]; norm_num⟩ ?_)
    all_goals
      rintro _ ⟨g, hg, rfl⟩
      exact (le_div_iff₀ hg).mpr (by simpa using hle g)

-- Client: the generator's Gibbs balance transports invariance to every continuous time.
example (t : ℝ) : (Two).gibbs J₁ ᵥ* ctmcTransition ((Two).generator J₁) t = (Two).gibbs J₁ :=
  ((Two).generator_balance J₁).vecMul_ctmcTransition ((Two).generator_rate J₁).sum_row t

end MathlibExt.Probability.SherringtonKirkpatrick
