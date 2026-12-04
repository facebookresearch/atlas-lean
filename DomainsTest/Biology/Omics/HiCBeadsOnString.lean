/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.HiCBeadsOnString
public import Mathlib.Tactic.NormNum

/-!
# Tests for bead configurations and contact rates of Hi-C loci

* the linear predictor of loci `0` and `1` at distance `e`, with features `e^{a i}`, `e^{b i}`,
  `e^{c i}` for distinct exponents and the distinct coefficients `(1, -2, 3, 5, 7)`, is `45`; at
  distance `e²` it is `43`, and at the junk distance `0` it is `47`;
* the spatial distance of `(0, 0, 0)` and `(1, 2, 2)` is `3`, and the contact rate of those beads
  is `e^{47} / 9`;
* `rescale` changes only the intercept, and only when `β₁ log c ≠ 0`;
* with unit features and coefficients `(log 6, -1, 0, 0, 0)` the rate at distance `d > 0` is
  `6 / d`; the likelihood of one pair at distance `2` with count `1` is `3 e^{-3}`, and doubling the
  distances changes it unless the intercept is rescaled;
* with three beads at `1`, `2`, `4` on a line and counts `0`, `1`, `2` on the pairs `(0, 1)`,
  `(0, 2)`, `(1, 2)`, the likelihood is the product of three Poisson probabilities, `9 e^{-11}`;
* the unnormalized posterior density multiplies the likelihood by the prior density.
-/

@[expose] public section

open Real
open MathlibExt.Probability.Statistics.PoissonLikelihood

namespace DomainsTest.Biology.Omics.HiCBeadsOnString

open Domains.Biology.Omics.HiCBeadsOnString

/-! ### The linear predictor -/

/-- Features `e^{a i}`, `e^{b i}`, `e^{c i}` with `a = (0, 1, 2)`, `b = (2, 1, 0)` and
`c = (1, 3, 2)`. -/
noncomputable def featsE : LocusFeatures 3 where
  fragmentEnds := ![exp 0, exp 1, exp 2]
  gcContent := ![exp 2, exp 1, exp 0]
  mappability := ![exp 1, exp 3, exp 2]

/-- The coefficients `β₀ = 1`, `β₁ = -2`, `βenz = 3`, `βgcc = 5`, `βmap = 7`. -/
def coefA : Coefficients := ⟨1, -2, 3, 5, 7⟩

/-- At distance `e`, loci `0` and `1` have predictor `1 - 2 + 3 · 1 + 5 · 3 + 7 · 4 = 45`. -/
example : logRate featsE coefA 0 1 (exp 1) = 45 := by
  simp [logRate, featsE, coefA, log_mul, exp_ne_zero]
  norm_num

/-- At distance `e²` the distance term is `-4`, so the predictor is `43`. -/
example : logRate featsE coefA 0 1 (exp 2) = 43 := by
  simp [logRate, featsE, coefA, log_mul, exp_ne_zero]
  norm_num

/-- Junk value: at distance `0`, `log 0 = 0` drops the distance term. -/
example : logRate featsE coefA 0 1 0 = 47 := by
  simp [logRate, featsE, coefA, log_mul, exp_ne_zero]
  norm_num

/-- Loci `1` and `2` combine other exponents: `1 - 2 + 3 · 3 + 5 · 1 + 7 · 5 = 48`. -/
example : logRate featsE coefA 1 2 (exp 1) = 48 := by
  simp [logRate, featsE, coefA, log_mul, exp_ne_zero]
  norm_num

/-! ### Distances and contact rates -/

/-- Two beads at `(0, 0, 0)` and `(1, 2, 2)`. -/
noncomputable def beads₂ : Configuration 3 := ![!₂[0, 0, 0], !₂[1, 2, 2], !₂[0, 0, 0]]

/-- The beads `(0, 0, 0)` and `(1, 2, 2)` are at distance `√(1 + 4 + 4) = 3`. -/
theorem dist_beads₂ : dist (beads₂ 0) (beads₂ 1) = 3 := by
  rw [dist_eq_sqrt, sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  simp [beads₂]
  norm_num

/-- The contact rate of those beads is `exp (47 - 2 log 3) = e^{47} / 9`. -/
example : contactRate featsE coefA beads₂ 0 1 = exp 47 / 9 := by
  have h : logRate featsE coefA 0 1 3 = 47 + -(2 * log 3) := by
    simp [logRate, featsE, coefA, log_mul, exp_ne_zero]
    ring
  rw [contactRate, dist_beads₂, h, exp_add, exp_neg, ← log_rpow (by norm_num : (0 : ℝ) < 3),
    exp_log (by positivity)]
  norm_num [div_eq_mul_inv]

/-! ### Rescaling the intercept -/

/-- `rescale (e)` replaces `β₀ = 1` by `1 - (-2) · 1 = 3`. -/
example : (coefA.rescale (exp 1)).β₀ = 3 := by
  simp only [Coefficients.rescale, coefA, log_exp]
  norm_num

/-- `rescale` keeps the other coefficients. -/
example : (coefA.rescale (exp 1)).β₁ = -2 ∧ (coefA.rescale (exp 1)).βenz = 3 ∧
    (coefA.rescale (exp 1)).βgcc = 5 ∧ (coefA.rescale (exp 1)).βmap = 7 := by
  simp [Coefficients.rescale, coefA]

/-- With `β₁ ≠ 0` and `c ≠ 1`, `rescale` changes the coefficients. -/
example : coefA.rescale (exp 1) ≠ coefA := by
  intro h
  have := congrArg Coefficients.β₀ h
  simp only [Coefficients.rescale, coefA, log_exp] at this
  norm_num at this

/-- At `c = 1`, `rescale` changes nothing. -/
example : coefA.rescale 1 = coefA := by
  simp [Coefficients.rescale, coefA]

/-! ### Likelihoods -/

/-- Unit features: every feature product has logarithm `0`. -/
def unitFeats (n : ℕ) : LocusFeatures n := ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- The coefficients `(log 6, -1, 0, 0, 0)`. -/
noncomputable def coef6 : Coefficients := ⟨log 6, -1, 0, 0, 0⟩

/-- With unit features and `coef6`, the rate of loci at distance `d > 0` is `6 / d`. -/
theorem contactRate_coef6 {n : ℕ} (x : Configuration n) (i j : Fin n)
    (h : 0 < dist (x i) (x j)) : contactRate (unitFeats n) coef6 x i j = 6 / dist (x i) (x j) := by
  simp only [contactRate, logRate, unitFeats, coef6, mul_one, log_one, mul_zero, add_zero]
  rw [exp_add, exp_log (by norm_num), neg_one_mul, exp_neg, exp_log h, div_eq_mul_inv]

/-- The unit vector along the first axis of `ℝ³`. -/
noncomputable def e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- Points on the first axis are at distance `|a - b|`. -/
theorem dist_axis (a b : ℝ) : dist (a • e₀) (b • e₀) = |a - b| := by
  have he : ‖e₀‖ = 1 := by simp [e₀]
  rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]

/-- Two beads at `0` and `2` on the first axis. -/
noncomputable def pairAt2 : Configuration 2 := fun i => (2 * (i : ℕ) : ℝ) • e₀

/-- Two beads at `0` and `4` on the first axis: `pairAt2` with doubled distances. -/
noncomputable def pairAt4 : Configuration 2 := fun i => (4 * (i : ℕ) : ℝ) • e₀

theorem dist_pairAt2 : dist (pairAt2 0) (pairAt2 1) = 2 := by
  simp only [pairAt2, dist_axis]
  norm_num

theorem dist_pairAt4 : dist (pairAt4 0) (pairAt4 1) = 4 := by
  simp only [pairAt4, dist_axis]
  norm_num

/-- The one pair `(0, 1)` of two loci. -/
def p01₂ : LocusPair 2 := ⟨(0, 1), by decide⟩

theorem univ_locusPair_two : (Finset.univ : Finset (LocusPair 2)) = {p01₂} := by decide

/-- One pair at distance `2` has rate `3`, so a count of `1` has likelihood `3 e^{-3}`. -/
example : likelihood (unitFeats 2) coef6 pairAt2 (fun _ => 1) = 3 * exp (-3) := by
  rw [likelihood, univ_locusPair_two, Finset.prod_singleton]
  simp only [p01₂, poissonLik]
  rw [contactRate_coef6 pairAt2 0 1 (by rw [dist_pairAt2]; norm_num), dist_pairAt2]
  norm_num
  ring

/-- Doubling the distances halves the rate to `3 / 2` and changes the likelihood. -/
example : likelihood (unitFeats 2) coef6 pairAt4 (fun _ => 1) ≠
    likelihood (unitFeats 2) coef6 pairAt2 (fun _ => 1) := by
  rw [likelihood, likelihood, univ_locusPair_two, Finset.prod_singleton, Finset.prod_singleton]
  simp only [p01₂, poissonLik]
  rw [contactRate_coef6 pairAt4 0 1 (by rw [dist_pairAt4]; norm_num),
    contactRate_coef6 pairAt2 0 1 (by rw [dist_pairAt2]; norm_num), dist_pairAt2, dist_pairAt4]
  intro h
  have h1 : exp (-(6 / 4 : ℝ)) = 2 * exp (-(6 / 2)) := by
    norm_num at h
    linarith
  have h2 : exp (3 / 2 : ℝ) = exp (-(6 / 4)) * exp 3 := by
    rw [← exp_add]
    norm_num
  have h3 : exp (-(6 / 2) : ℝ) * exp 3 = 1 := by
    rw [← exp_add]
    norm_num
  have h4 : exp (3 / 2 : ℝ) = 2 := by
    rw [h2, h1, mul_assoc, h3, mul_one]
  linarith [add_one_le_exp (3 / 2 : ℝ)]

/-- Rescaling the intercept to `log 6 + log 2 = log 12` restores the rate `12 / 4 = 3`. -/
example : likelihood (unitFeats 2) (coef6.rescale 2) pairAt4 (fun _ => 1) =
    likelihood (unitFeats 2) coef6 pairAt2 (fun _ => 1) := by
  rw [likelihood, likelihood, univ_locusPair_two, Finset.prod_singleton, Finset.prod_singleton]
  simp only [p01₂]
  rw [contactRate_coef6 pairAt2 0 1 (by rw [dist_pairAt2]; norm_num), dist_pairAt2]
  have h : contactRate (unitFeats 2) (coef6.rescale 2) pairAt4 0 1 = 6 / 2 := by
    simp only [contactRate, logRate, unitFeats, coef6, Coefficients.rescale, mul_one, log_one,
      mul_zero, add_zero, dist_pairAt4]
    rw [show log 6 - -1 * log 2 + -1 * log 4 = log (6 * 2 / 4) by
      rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]; ring,
      exp_log (by norm_num)]
    norm_num
  rw [h]

/-- Three beads at `1`, `2` and `4` on the first axis. -/
noncomputable def line₃ : Configuration 3 := fun i => (![1, 2, 4] i : ℝ) • e₀

theorem dist_line₃_01 : dist (line₃ 0) (line₃ 1) = 1 := by
  rw [show line₃ 0 = (1 : ℝ) • e₀ from rfl, show line₃ 1 = (2 : ℝ) • e₀ from rfl, dist_axis]
  norm_num

theorem dist_line₃_02 : dist (line₃ 0) (line₃ 2) = 3 := by
  rw [show line₃ 0 = (1 : ℝ) • e₀ from rfl, show line₃ 2 = (4 : ℝ) • e₀ from rfl, dist_axis]
  norm_num

theorem dist_line₃_12 : dist (line₃ 1) (line₃ 2) = 2 := by
  rw [show line₃ 1 = (2 : ℝ) • e₀ from rfl, show line₃ 2 = (4 : ℝ) • e₀ from rfl, dist_axis]
  norm_num

/-- The pair `(0, 1)` of three loci. -/
def q01 : LocusPair 3 := ⟨(0, 1), by decide⟩

/-- The pair `(0, 2)` of three loci. -/
def q02 : LocusPair 3 := ⟨(0, 2), by decide⟩

/-- The pair `(1, 2)` of three loci. -/
def q12 : LocusPair 3 := ⟨(1, 2), by decide⟩

theorem univ_locusPair_three : (Finset.univ : Finset (LocusPair 3)) = {q01, q02, q12} := by
  decide

/-- Counts `0`, `1`, `2` on the pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
def counts₃ (p : LocusPair 3) : ℕ := if p = q02 then 1 else if p = q12 then 2 else 0

theorem counts₃_q01 : counts₃ q01 = 0 := by decide

theorem counts₃_q02 : counts₃ q02 = 1 := by decide

theorem counts₃_q12 : counts₃ q12 = 2 := by decide

/-- The rates of the three pairs are `6 / 1`, `6 / 3` and `6 / 2`, so the likelihood of the counts
`0`, `1`, `2` is `e^{-6} · 2 e^{-2} · (9 / 2) e^{-3} = 9 e^{-11}`; a product over all ordered pairs
or over the other orientation of a pair would give another value. -/
example : likelihood (unitFeats 3) coef6 line₃ counts₃ = 9 * exp (-11) := by
  rw [likelihood, univ_locusPair_three, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, counts₃_q01, counts₃_q02, counts₃_q12]
  simp only [q01, q02, q12, poissonLik]
  rw [contactRate_coef6 line₃ 0 1 (by rw [dist_line₃_01]; norm_num),
    contactRate_coef6 line₃ 0 2 (by rw [dist_line₃_02]; norm_num),
    contactRate_coef6 line₃ 1 2 (by rw [dist_line₃_12]; norm_num), dist_line₃_01, dist_line₃_02,
    dist_line₃_12]
  rw [show (-11 : ℝ) = -(6 / 1) + -(6 / 3) + -(6 / 2) by norm_num, exp_add, exp_add]
  norm_num
  ring

/-! ### Posterior density -/

/-- A prior density `β₁² + 1` on the coefficients. -/
def priorSq (β : Coefficients) : ℝ := β.β₁ ^ 2 + 1

theorem priorSq_coef6 : priorSq coef6 = 2 := by norm_num [priorSq, coef6]

/-- The posterior density multiplies the likelihood `3 e^{-3}` by the prior density `2`. -/
example : posteriorDensity (unitFeats 2) priorSq coef6 pairAt2 (fun _ => 1) = 6 * exp (-3) := by
  rw [posteriorDensity, priorSq_coef6, likelihood, univ_locusPair_two, Finset.prod_singleton]
  simp only [p01₂, poissonLik]
  rw [contactRate_coef6 pairAt2 0 1 (by rw [dist_pairAt2]; norm_num), dist_pairAt2]
  norm_num
  ring

/-- The posterior density is not the likelihood alone. -/
example : posteriorDensity (unitFeats 2) priorSq coef6 pairAt2 (fun _ => 1) ≠
    likelihood (unitFeats 2) coef6 pairAt2 (fun _ => 1) := by
  rw [posteriorDensity, priorSq_coef6]
  have hL : 0 < likelihood (unitFeats 2) coef6 pairAt2 (fun _ => 1) :=
    Finset.prod_pos fun p _ => by
      unfold poissonLik
      exact div_pos (mul_pos (exp_pos _) (pow_pos (contactRate_pos _ _ _ _ _) _))
        (by positivity)
  intro h
  linarith

/-! ### The invariance theorems on concrete data -/

/-- A reflection of the line configuration leaves its likelihood unchanged. -/
example : likelihood (unitFeats 3) coef6 (fun i => -line₃ i) counts₃ =
    likelihood (unitFeats 3) coef6 line₃ counts₃ := by
  have h := congruent_linearIsometry_add
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))).toLinearIsometry 0 line₃
  exact likelihood_eq_of_congruent _ _ (by simpa using h) counts₃

/-- Doubling the line configuration about the origin and rescaling the intercept leaves the
likelihood unchanged. -/
example : likelihood (unitFeats 3) (coef6.rescale 2) (fun i => (2 : ℝ) • line₃ i) counts₃ =
    likelihood (unitFeats 3) coef6 line₃ counts₃ := by
  have hinj : Function.Injective line₃ := by
    intro a b hab
    have h0 : dist (line₃ a) (line₃ b) = 0 := by rw [hab, dist_self]
    simp only [line₃, dist_axis] at h0
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num at h0
  simpa using likelihood_smul_linearIsometry_add (unitFeats 3) coef6 two_pos
    (LinearIsometry.id) 0 hinj counts₃

end DomainsTest.Biology.Omics.HiCBeadsOnString
