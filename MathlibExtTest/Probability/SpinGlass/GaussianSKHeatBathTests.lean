/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SpinGlass.GaussianSKHeatBath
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
