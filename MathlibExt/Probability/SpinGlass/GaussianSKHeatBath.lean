/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the following files in OpenAI's `openai/math`, revision
`3344da59991ed94f9ba711217b29c1d760badfa6`:
* `lean/ComparatorChallenges/CriticalSK.lean`: disorder, energy, kernel and mixing-time definitions.
* `lean/ComparatorChallenges/CriticalSKMixing.lean`: worst-start continuous and discrete cutoffs.
* `lean/ComparatorChallenges/SKBarriers.lean`: reflected couplings and the local-field site update.
* `lean/ComparatorChallenges/SKHighTemperature.lean`: conditional variance and Rayleigh formulas.
* `lean/ComparatorChallenges/SKRatio.lean`: mixing at a specified total variation tolerance.
Copyright (c) OpenAI.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (the repository credits its artifacts to an unnamed OpenAI model).
Adapted portions: `symCoupling`, `energySum`, `fieldSum`, `gibbsMass`, `siteUpdate`,
`averageUpdate`, `rateSum`, and the disorder, distance, mixing and variance formulas used by
`gaussianSKHeatBath`.
-/

module

public import MathlibExt.Probability.SpinGlass.SKHeatBathData
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.FiniteProbability

import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Probability.DirichletForm.SpectralGap
import Mathlib.Tactic.Ring

/-!
# Gaussian SK energy and the single-site heat bath

For `0 < n` and real inverse temperature `β`, one centered Gaussian of variance `1/n`
is drawn per unordered pair of distinct sites. For each realization, the positive-sign
zero-field energy determines the Gibbs law and single-site updates, with one clock per site
in continuous time. Both mixing times are worst-start, at a specified total variation tolerance.
The gap numerators sum the Gibbs-expected site conditional variances in continuous time
and average them in discrete time.

## References

* OpenAI, `CriticalSK.lean`, lines 20–74 (critical disorder, kernels and mixing times):
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalSK.lean#L20-L74
* OpenAI, `SKBarriers.lean`, lines 14–59 (standard Gaussian convention and local-field update):
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKBarriers.lean#L14-L59
* OpenAI, `SKHighTemperature.lean`, lines 34–62 (conditional variances and Rayleigh quotient):
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKHighTemperature.lean#L34-L62
* OpenAI, `SKRatio.lean`, lines 49–57 (variable total variation tolerance):
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SKRatio.lean#L49-L57
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExt.Probability.SherringtonKirkpatrick

local notation "Config" => fun n : ℕ => Fin n → Bool
local notation "Edges" => fun n : ℕ => {p : Fin n × Fin n // Prod.fst p < Prod.snd p}
local notation "Disorder" => fun n : ℕ => Edges n → ℝ
local notation "Transition" => fun n : ℕ => Matrix (Config n) (Config n) ℝ

variable {n : ℕ}

private def upper (J : Disorder n) (i j : Fin n) : ℝ :=
  if h : i < j then J ⟨(i, j), h⟩ else 0

private def symCoupling (J : Disorder n) (i j : Fin n) : ℝ := upper J i j + upper J j i

private lemma symCoupling_diag (J : Disorder n) (i : Fin n) : symCoupling J i i = 0 := by
  simp [symCoupling, upper]

private noncomputable def energySum (J : Disorder n) (x : Config n) : ℝ :=
  ∑ i, ∑ j, upper J i j * spin (x i) * spin (x j)

private noncomputable def fieldSum (J : Disorder n) (x : Config n) (i : Fin n) : ℝ :=
  ∑ j, symCoupling J i j * spin (x j)

private lemma fieldSum_eq (J : Disorder n) {x y : Config n} {i : Fin n}
    (h : ∀ j, j ≠ i → y j = x j) : fieldSum J x i = fieldSum J y i := by
  apply sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp [symCoupling_diag]
  · rw [h j hj]

private lemma energySum_sub (J : Disorder n) {x y : Config n} {i : Fin n}
    (h : ∀ j, j ≠ i → y j = x j) :
    energySum J y - energySum J x = (spin (y i) - spin (x i)) * fieldSum J x i := by
  let d := spin (y i) - spin (x i)
  let A := fun a b => if a = i then upper J i b * spin (x b) else 0
  let B := fun a b => if b = i then upper J a i * spin (x a) else 0
  calc
    energySum J y - energySum J x = ∑ a, ∑ b, d * (A a b + B a b) := by
      simp only [energySum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases ha : a = i <;> by_cases hb : b = i
      · subst a b
        simp [A, B, upper]
      · subst a
        simp only [A, B, ite_eq_left rfl, ite_eq_right hb, add_zero, h b hb, d]
        ring
      · subst b
        simp only [A, B, ite_eq_right ha, ite_eq_left rfl, zero_add, h a ha, d]
        ring
      · simp [A, B, ha, hb, h a ha, h b hb]
    _ = d * ((∑ b, upper J i b * spin (x b)) + ∑ a, upper J a i * spin (x a)) := by
      simp only [← mul_sum, sum_add_distrib]
      congr 1
      rw [sum_comm (f := A)]
      simp [A, B]
    _ = (spin (y i) - spin (x i)) * fieldSum J x i := by
      simp only [d, fieldSum, symCoupling, add_mul, sum_add_distrib]

private noncomputable def gibbsMass (β : ℝ) (J : Disorder n) : Config n → ℝ :=
  Real.softmax fun x => β * energySum J x

private noncomputable def siteUpdate (β : ℝ) (J : Disorder n) (i : Fin n) : Transition n :=
  Matrix.of fun x y => if ∀ j, j ≠ i → y j = x j then
    Real.softmax (fun b : Bool => β * spin b * fieldSum J x i) (y i) else 0

private lemma siteUpdate_nonneg (β : ℝ) (J : Disorder n) (i : Fin n) (x y : Config n) :
    0 ≤ siteUpdate β J i x y := by
  simp only [siteUpdate, Matrix.of_apply]
  split
  · exact (Real.softmax_pos _ _).le
  · exact le_rfl

private lemma siteUpdate_sum (β : ℝ) (J : Disorder n) (i : Fin n) (x : Config n) :
    ∑ y, siteUpdate β J i x y = 1 := by
  let e : Bool ↪ Config n := ⟨Function.update x i, fun a b h => by
    simpa only [Function.update_self] using congrFun h i⟩
  calc
    ∑ y, siteUpdate β J i x y = ∑ y ∈ univ.map e, siteUpdate β J i x y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      simp only [siteUpdate, Matrix.of_apply]
      refine ite_eq_right fun h => hy (mem_map.mpr ⟨y i, mem_univ _, ?_⟩)
      funext j
      by_cases hj : j = i
      · subst j
        exact Function.update_self ..
      · exact (Function.update_of_ne hj _ _).trans (h j hj).symm
    _ = ∑ b : Bool, Real.softmax (fun a : Bool => β * spin a * fieldSum J x i) b := by
      rw [sum_map]
      apply sum_congr rfl
      intro b _
      have hb (j : Fin n) (hj : j ≠ i) : (Function.update x i b) j = x j :=
        Function.update_of_ne hj b x
      change siteUpdate β J i x (Function.update x i b) = _
      simp only [siteUpdate, Matrix.of_apply, ite_eq_left hb, Function.update_self]
    _ = 1 := Real.sum_softmax _

private lemma siteUpdate_balance (β : ℝ) (J : Disorder n) (i : Fin n) :
    IsDetailedBalance (gibbsMass β J) (siteUpdate β J i) := by
  intro x y
  by_cases h : ∀ j, j ≠ i → y j = x j
  · have h' : ∀ j, j ≠ i → x j = y j := fun j hj => (h j hj).symm
    simp only [siteUpdate, Matrix.of_apply, ite_eq_left h, ite_eq_left h', ← fieldSum_eq J h,
      gibbsMass, Real.softmax, ← mul_div_mul_comm, ← Real.exp_add]
    congr 2
    linarith only [congrArg (β * ·) (energySum_sub J h)]
  · have h' : ¬ ∀ j, j ≠ i → x j = y j := fun h' => h fun j hj => (h' j hj).symm
    simp [siteUpdate, h, h']

private noncomputable def averageUpdate (β : ℝ) (J : Disorder n) : Transition n :=
  (n : ℝ)⁻¹ • ∑ i, siteUpdate β J i

private noncomputable def rateSum (β : ℝ) (J : Disorder n) : Transition n :=
  ∑ i, (siteUpdate β J i - 1)

private lemma averageUpdate_stochastic (hn : 0 < n) (β : ℝ) (J : Disorder n) :
    averageUpdate β J ∈ Matrix.rowStochastic ℝ (Config n) := by
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  simp only [averageUpdate, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine ⟨fun x y => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => siteUpdate_nonneg β J i x y), fun x => ?_⟩
  rw [← mul_sum, sum_comm]
  simp [siteUpdate_sum, (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']

private lemma rateSum_rate (β : ℝ) (J : Disorder n) : IsRateMatrix (rateSum β J) where
  nonneg_of_ne := by
    intro x y h
    simp only [rateSum, Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]
    exact sum_nonneg fun i _ => siteUpdate_nonneg β J i x y
  sum_row x := by
    simp only [rateSum, Matrix.sum_apply, Matrix.sub_apply]
    rw [sum_comm]
    simp [sum_sub_distrib, siteUpdate_sum, Matrix.one_apply]

private lemma averageUpdate_balance (β : ℝ) (J : Disorder n) :
    IsDetailedBalance (gibbsMass β J) (averageUpdate β J) := by
  intro x y
  simp only [averageUpdate, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [mul_left_comm (gibbsMass β J x), mul_left_comm (gibbsMass β J y)]
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => siteUpdate_balance β J i x y

private lemma rateSum_balance (β : ℝ) (J : Disorder n) :
    IsDetailedBalance (gibbsMass β J) (rateSum β J) := by
  intro x y
  simp only [rateSum, Matrix.sum_apply, Matrix.sub_apply, mul_sum, mul_sub]
  apply sum_congr rfl
  intro i _
  rw [siteUpdate_balance β J i x y]
  by_cases h : x = y
  · subst y
    rfl
  · simp [Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]

private noncomputable def expectedSiteVariance (β : ℝ) (J : Disorder n) (f : Config n → ℝ) : ℝ :=
  ∑ i, FiniteProbability.expectation (gibbsMass β J)
    (fun x => FiniteProbability.variance (siteUpdate β J i x) f)

private noncomputable def skGap (β : ℝ) (J : Disorder n) : ℝ :=
  DirichletForm.spectralGap (gibbsMass β J)
    (fun x => (Real.softmax_pos (fun z => β * energySum J z) x).le)
    (Real.sum_softmax (fun z => β * energySum J z)) (averageUpdate β J)

private lemma weightedVariance_eq (w f : Config n → ℝ) (hw : ∑ x, w x = 1) :
    DirichletForm.weightedVariance w f = FiniteProbability.variance w f := by
  rw [DirichletForm.weightedVariance, FiniteProbability.variance_eq_sub hw]
  simp only [FiniteProbability.expectation_eq_dotProduct, dotProduct]
  have expandTerm (x y : Config n) : (f x - f y) ^ 2 * (w x * w y) =
      (w x * (f x * f x)) * w y - 2 * (w x * f x) * (w y * f y) +
        w x * (w y * (f y * f y)) := by ring
  simp only [expandTerm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw, mul_one]
  simp only [← sum_mul, hw, one_mul]
  rw [← mul_sum]
  ring_nf

-- A row has a common conditional mean on its support. Detailed balance then transports
-- the row's second moment and the product with this mean back to Gibbs expectation.
private lemma site_variance_eq_form (β : ℝ) (J : Disorder n) (i : Fin n) (f : Config n → ℝ) :
    FiniteProbability.expectation (gibbsMass β J)
        (fun x => FiniteProbability.variance (siteUpdate β J i x) f) =
      DirichletForm.form (gibbsMass β J) (siteUpdate β J i - 1) f f := by
  let w := gibbsMass β J
  let p := siteUpdate β J i
  let m := p *ᵥ f
  have rowSum (x : Config n) : ∑ y, p x y = 1 := siteUpdate_sum β J i x
  have balance : IsDetailedBalance w p := siteUpdate_balance β J i
  have meanEq (x : Config n) (g : Config n → ℝ) :
      FiniteProbability.expectation (p x) g = (p *ᵥ g) x :=
    FiniteProbability.expectation_eq_dotProduct _ _
  have transport (g : Config n → ℝ) : (∑ x, w x * (p *ᵥ g) x) = ∑ y, w y * g y := by
    simp only [Matrix.mulVec, dotProduct, mul_sum, ← mul_assoc]
    calc
      (∑ x, ∑ y, w x * p x y * g y) = ∑ x, ∑ y, w y * p y x * g y :=
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg (· * g y) (balance x y)
      _ = ∑ y, ∑ x, w y * p y x * g y := sum_comm
      _ = ∑ y, w y * g y := by
        apply sum_congr rfl
        intro y _
        rw [← sum_mul, ← mul_sum, rowSum, mul_one]
  have sameRow (x y : Config n) (h : ∀ j, j ≠ i → y j = x j) : p x = p y := by
    funext z
    have hz : (∀ j, j ≠ i → z j = x j) ↔ ∀ j, j ≠ i → z j = y j := by
      exact ⟨fun hx j hj => (hx j hj).trans (h j hj).symm, fun hy j hj => (hy j hj).trans (h j hj)⟩
    simp only [p, siteUpdate, Matrix.of_apply, fieldSum_eq J h, hz]
  have meanProduct (x : Config n) : (p *ᵥ (fun y => f y * m y)) x = m x ^ 2 := by
    change (∑ y, p x y * (f y * m y)) = _
    calc
      (∑ y, p x y * (f y * m y)) = ∑ y, p x y * f y * m x := by
        apply sum_congr rfl
        intro y _
        by_cases h : ∀ j, j ≠ i → y j = x j
        · have hm : m x = m y := congrArg (fun q => q ⬝ᵥ f) (sameRow x y h)
          rw [← hm, mul_assoc]
        · have hp : p x y = 0 := by simp only [p, siteUpdate, Matrix.of_apply, ite_eq_right h]
          simp [hp]
      _ = m x ^ 2 := by rw [← sum_mul, sq]; rfl
  change FiniteProbability.expectation w (fun x => FiniteProbability.variance (p x) f) =
    DirichletForm.form w (p - 1) f f
  have hvar (x : Config n) : FiniteProbability.variance (p x) f =
      (p *ᵥ (fun y => f y * f y)) x - (p *ᵥ (fun y => f y * m y)) x := by
    rw [FiniteProbability.variance_eq_sub (rowSum x), meanEq, meanEq, meanProduct]
    simp only [m, pow_two]
  rw [DirichletForm.form_sub_one_self_eq_sum_mul_sub_mulVec rowSum balance]
  simp only [FiniteProbability.expectation_eq_dotProduct, dotProduct, hvar,
    mul_sub, sum_sub_distrib, transport, mul_assoc, m]

private lemma average_form (hn : 0 < n) (β : ℝ) (J : Disorder n) (f : Config n → ℝ) :
    DirichletForm.form (gibbsMass β J) (averageUpdate β J - 1) f f =
      expectedSiteVariance β J f / n := by
  have hsum := (Matrix.mem_rowStochastic_iff_sum.mp (averageUpdate_stochastic hn β J)).2
  let a (i : Fin n) (x y : Config n) :=
    gibbsMass β J x * siteUpdate β J i x y * (f x - f y) * (f x - f y)
  have reorder : (∑ x, ∑ y, ∑ i, a i x y) = ∑ i, ∑ x, ∑ y, a i x y := by
    calc
      (∑ x, ∑ y, ∑ i, a i x y) = ∑ x, ∑ i, ∑ y, a i x y :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i, ∑ x, ∑ y, a i x y := sum_comm
  rw [DirichletForm.form_sub_one _ hsum]
  have site (i : Fin n) :
      FiniteProbability.expectation (gibbsMass β J)
        (fun x => FiniteProbability.variance (siteUpdate β J i x) f) =
      (1 / 2 : ℝ) * ∑ x, ∑ y, a i x y := by
    rw [site_variance_eq_form, DirichletForm.form_sub_one _ (siteUpdate_sum β J i)]
  have entry (x y : Config n) :
      gibbsMass β J x * averageUpdate β J x y * (f x - f y) * (f x - f y) =
        (n : ℝ)⁻¹ * ∑ i, a i x y := by
    simp only [averageUpdate, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [a]; ring
  simp only [entry, ← mul_sum, reorder, expectedSiteVariance, site, div_eq_mul_inv]
  ring

/-- **Gaussian SK energy and the single-site heat bath.** For `0 < n` and real inverse temperature
`β`, the disorder consists of independent centered Gaussians of variance `1/n`, one per `i < j`.
For a realization `J`, reflect these entries symmetrically with zero diagonal, and use the energy
`E(x) = ∑_{i<j} Jᵢⱼ spin(xᵢ) spin(xⱼ)` and normalized Gibbs weights proportional to `exp (β E(x))`.
The site matrix `Kᵢ` keeps the other spins and selects `a ∈ {-1, 1}` with mass
`exp (β a hᵢ) / (2 cosh (β hᵢ))`, with `hᵢ = ∑_{j≠i} Jᵢⱼ spin(xⱼ)`. The discrete matrix `K`
averages these site matrices; the rate-one-per-site generator `L` sums `Kᵢ - I`. The matrices
satisfy detailed balance with the Gibbs weights. Total variation is half the sum of absolute
differences.

At tolerance `ε : ℝ`, take the natural infimum over steps `k` for which every row of `K^k` is
within `ε` of Gibbs, and the real infimum over `t ≥ 0` for which every row of `exp (t L)` is within
`ε` of Gibbs, using the respective `sInf ∅` conventions if a cutoff set is empty. The discrete
and continuous gaps are real infima of the average and sum, respectively, of Gibbs-expected site
conditional variances divided by the Gibbs variance, over real observables of positive variance.

The critical model is `β = 1`. Equivalently one may divide standard Gaussian couplings by `√n`,
or absorb `β` into the couplings (variance `β²/n`) and use inverse temperature `1`; the scaling
identities below connect these conventions. See OpenAI, `CriticalSK.lean` lines 20–74,
`SKBarriers.lean` lines 14–59, `SKHighTemperature.lean` lines 34–62 and `SKRatio.lean` lines 49–57
at the revision in the module references. -/
noncomputable def gaussianSKHeatBath (n : ℕ) (hn : 0 < n) (β : ℝ) : SKHeatBathData n where
  disorderLaw := Measure.pi fun _ : Edges n => gaussianReal 0 (n : ℝ≥0)⁻¹
  disorderLaw_probability := inferInstance
  coupling := symCoupling
  energy := energySum
  localField := fieldSum
  gibbs := gibbsMass β
  gibbs_pos := fun J x => Real.softmax_pos (fun z => β * energySum J z) x
  gibbs_sum := fun J => Real.sum_softmax (fun z => β * energySum J z)
  siteKernel := siteUpdate β
  site_stochastic := fun J i => Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨siteUpdate_nonneg β J i, siteUpdate_sum β J i⟩
  discreteKernel := averageUpdate β
  discrete_stochastic := averageUpdate_stochastic hn β
  generator := rateSum β
  generator_rate := rateSum_rate β
  site_balance := siteUpdate_balance β
  discrete_balance := averageUpdate_balance β
  generator_balance := rateSum_balance β
  totalVariation J p := MarkovMixing.tvDist p (gibbsMass β J)
  discreteMixingTime J ε := sInf {k : ℕ |
    ∀ x, MarkovMixing.tvDist ((averageUpdate β J ^ k) x) (gibbsMass β J) ≤ ε}
  continuousMixingTime J ε := sInf {t : ℝ | 0 ≤ t ∧
    ∀ x, MarkovMixing.tvDist (ctmcTransition (rateSum β J) t x) (gibbsMass β J) ≤ ε}
  conditionalVariance J i f x := FiniteProbability.variance (siteUpdate β J i x) f
  discreteGap J := skGap β J
  continuousGap J := (n : ℝ) * skGap β J

variable {hn : 0 < n} {β : ℝ}

/-- **One marginal of the Gaussian SK disorder.** Evaluating at any upper-triangle pair gives the
centered Gaussian of variance `1/n`. -/
theorem gaussianSKHeatBath_disorder_map_eval (e : Edges n) :
    (gaussianSKHeatBath n hn β).disorderLaw.map (fun J => J e) =
      gaussianReal 0 (n : ℝ≥0)⁻¹ := by
  exact (measurePreserving_eval (μ := fun _ : Edges n => gaussianReal 0 (n : ℝ≥0)⁻¹) e).map_eq

/-- **Scaling the standard Gaussian disorder.** Dividing each independent standard Gaussian
coupling by `√n` gives the disorder law of the Gaussian SK model. -/
theorem gaussianSKHeatBath_disorder_eq_map_standard :
    (gaussianSKHeatBath n hn β).disorderLaw =
      (Measure.pi fun _ : Edges n => gaussianReal 0 1).map (fun J e => J e / Real.sqrt n) := by
  change Measure.pi (fun _ : Edges n => gaussianReal 0 (n : ℝ≥0)⁻¹) = _
  rw [Measure.pi_map_pi (f := fun _ : Edges n => fun x : ℝ => x / Real.sqrt n)
    (fun _ => by fun_prop)]
  congr 1
  funext e
  rw [gaussianReal_map_div_const, zero_div, one_div]
  congr 2
  ext
  exact (Real.sq_sqrt (Nat.cast_nonneg n)).symm

/-- **Absorbing inverse temperature into the Gaussian disorder.** Multiplying each coupling by
`β` gives independent centered Gaussians of variance `β²/n`, also for `β = 0`. -/
theorem gaussianSKHeatBath_disorder_map_mul :
    (gaussianSKHeatBath n hn β).disorderLaw.map (fun J e => β * J e) =
      Measure.pi (fun _ : Edges n => gaussianReal 0 (Real.toNNReal (β ^ 2 / n))) := by
  change (Measure.pi fun _ : Edges n => gaussianReal 0 (n : ℝ≥0)⁻¹).map _ = _
  rw [Measure.pi_map_pi (f := fun _ : Edges n => (β * ·)) (fun _ => by fun_prop)]
  congr 1
  funext e
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, NNReal.coe_inv,
    NNReal.coe_natCast, div_eq_mul_inv]
  rfl

/-- **Entries of the reflected SK coupling matrix.** An upper-triangle entry is the specified
coupling, and a lower-triangle entry uses its transpose; the diagonal is zero. -/
theorem gaussianSKHeatBath_coupling_apply (J : Disorder n) (i j : Fin n) :
    (gaussianSKHeatBath n hn β).coupling J i j =
      if h : i < j then J ⟨(i, j), h⟩ else if h : j < i then J ⟨(j, i), h⟩ else 0 := by
  change symCoupling J i j = _
  by_cases h : i < j
  · simp [symCoupling, upper, h, not_lt_of_ge h.le]
  · simp [symCoupling, upper, h]

/-- **Energy as an upper-triangle sum.** Each ordered pair with `i < j` contributes its coupling
multiplied by the two spins; all other pairs contribute zero. -/
theorem gaussianSKHeatBath_energy_eq (J : Disorder n) (x : Config n) :
    (gaussianSKHeatBath n hn β).energy J x =
      ∑ i, ∑ j, if h : i < j then J ⟨(i, j), h⟩ * spin (x i) * spin (x j) else 0 := by
  change energySum J x = _
  unfold energySum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j <;> simp [upper, h]

/-- **Local field as an off-diagonal sum.** The local field is the sum over the sites other than
`i` of the corresponding reflected couplings times their spins. -/
theorem gaussianSKHeatBath_localField_eq (J : Disorder n) (x : Config n) (i : Fin n) :
    (gaussianSKHeatBath n hn β).localField J x i =
      ∑ j ∈ univ.erase i, (gaussianSKHeatBath n hn β).coupling J i j * spin (x j) := by
  change fieldSum J x i = ∑ j ∈ univ.erase i, symCoupling J i j * spin (x j)
  rw [fieldSum, ← sum_erase_add _ _ (mem_univ i), symCoupling_diag, zero_mul, add_zero]

/-- **Gibbs mass as a normalized exponential.** For the specified realization and inverse
 temperature, normalize the exponential of `β` times the energy over all configurations. -/
theorem gaussianSKHeatBath_gibbs_eq (J : Disorder n) (x : Config n) :
    (gaussianSKHeatBath n hn β).gibbs J x =
      Real.exp (β * (gaussianSKHeatBath n hn β).energy J x) /
        ∑ y, Real.exp (β * (gaussianSKHeatBath n hn β).energy J y) := by rfl

/-- **Single-site heat-bath entries.** The transition is zero if any other site differs. Otherwise
its mass is the exponential of the selected spin times `β hᵢ`, divided by `2 cosh (β hᵢ)`. -/
theorem gaussianSKHeatBath_siteKernel_apply (J : Disorder n) (i : Fin n) (x y : Config n) :
    (gaussianSKHeatBath n hn β).siteKernel J i x y =
      if ∀ j, j ≠ i → y j = x j then
        Real.exp (β * spin (y i) * (gaussianSKHeatBath n hn β).localField J x i) /
          (2 * Real.cosh (β * (gaussianSKHeatBath n hn β).localField J x i)) else 0 := by
  simp only [gaussianSKHeatBath, siteUpdate, Matrix.of_apply, Real.softmax]
  split
  · congr 1
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [spin]
    ring
  · rfl

/-- **A discrete step is a uniformly chosen site update.** Each entry is the sum of the `n` site
entries divided by `n`. -/
theorem gaussianSKHeatBath_discreteKernel_apply (J : Disorder n) (x y : Config n) :
    (gaussianSKHeatBath n hn β).discreteKernel J x y =
      (∑ i, (gaussianSKHeatBath n hn β).siteKernel J i x y) / n := by
  simp [gaussianSKHeatBath, averageUpdate, Matrix.smul_apply, Matrix.sum_apply, div_eq_inv_mul]

/-- **The continuous generator runs at rate one per site.** It is `n` times the one-step discrete
update minus identity, with the factor `n` multiplying the whole difference. -/
theorem gaussianSKHeatBath_generator_eq (J : Disorder n) :
    (gaussianSKHeatBath n hn β).generator J =
      (n : ℝ) • ((gaussianSKHeatBath n hn β).discreteKernel J - 1) := by
  change rateSum β J = (n : ℝ) • (averageUpdate β J - 1)
  rw [rateSum, sum_sub_distrib, averageUpdate, smul_sub, smul_smul,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne', one_smul]
  simp only [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- **SK total variation relative to Gibbs.** For any real weight function on the configurations,
take half the sum of absolute coordinate differences from the Gibbs weights. -/
theorem gaussianSKHeatBath_totalVariation_eq (J : Disorder n) (p : Config n → ℝ) :
    (gaussianSKHeatBath n hn β).totalVariation J p =
      (∑ y, |p y - (gaussianSKHeatBath n hn β).gibbs J y|) / 2 :=
  MarkovMixing.tvDist_eq_sum_abs_sub_div_two _ _

/-- **Discrete worst-start SK mixing time.** At real tolerance `ε`, take the natural infimum over
step counts at which every deterministic start is within `ε` of Gibbs. The empty case is `sInf ∅`
in `ℕ`. -/
theorem gaussianSKHeatBath_discreteMixingTime_eq (J : Disorder n) (ε : ℝ) :
    (gaussianSKHeatBath n hn β).discreteMixingTime J ε =
      sInf {k : ℕ | ∀ x, (gaussianSKHeatBath n hn β).totalVariation J
        (((gaussianSKHeatBath n hn β).discreteKernel J ^ k) x) ≤ ε} := by rfl

/-- **Continuous worst-start SK mixing time.** At real tolerance `ε`, take the real infimum over
nonnegative times at which every deterministic start is within `ε` of Gibbs. The empty case is
`sInf ∅` in `ℝ`. -/
theorem gaussianSKHeatBath_continuousMixingTime_eq (J : Disorder n) (ε : ℝ) :
    (gaussianSKHeatBath n hn β).continuousMixingTime J ε =
      sInf {t : ℝ | 0 ≤ t ∧ ∀ x, (gaussianSKHeatBath n hn β).totalVariation J
        (ctmcTransition ((gaussianSKHeatBath n hn β).generator J) t x) ≤ ε} := by rfl

/-- **Conditional variance for a site.** For a real observable `f`, its conditional variance at
`x` is the variance under the row of the update at that site starting from `x`. -/
theorem gaussianSKHeatBath_conditionalVariance_eq (J : Disorder n) (i : Fin n)
    (f : Config n → ℝ) (x : Config n) :
    (gaussianSKHeatBath n hn β).conditionalVariance J i f x =
      FiniteProbability.variance ((gaussianSKHeatBath n hn β).siteKernel J i x) f := by rfl

/-- **Rayleigh quotient for the discrete SK gap.** The numerator averages the Gibbs-expected
site variances, and the real infimum is over observables of strictly positive Gibbs variance. -/
theorem gaussianSKHeatBath_discreteGap_eq (J : Disorder n) :
    (gaussianSKHeatBath n hn β).discreteGap J = sInf {r : ℝ | ∃ f : Config n → ℝ,
      0 < FiniteProbability.variance ((gaussianSKHeatBath n hn β).gibbs J) f ∧
      r = ((∑ i, FiniteProbability.expectation ((gaussianSKHeatBath n hn β).gibbs J)
        ((gaussianSKHeatBath n hn β).conditionalVariance J i f)) / n) /
        FiniteProbability.variance ((gaussianSKHeatBath n hn β).gibbs J) f} := by
  change skGap β J = sInf _
  unfold skGap DirichletForm.spectralGap
  congr 1
  ext r
  have hsum : ∑ x, gibbsMass β J x = 1 := Real.sum_softmax _
  have hnonneg (f : Config n → ℝ) : 0 ≤ FiniteProbability.variance (gibbsMass β J) f :=
    FiniteProbability.variance_nonneg (fun x => (Real.softmax_pos _ x).le) f
  have hpos (f : Config n → ℝ) : FiniteProbability.variance (gibbsMass β J) f ≠ 0 ↔
      0 < FiniteProbability.variance (gibbsMass β J) f :=
    ⟨fun h => lt_of_le_of_ne (hnonneg f) (Ne.symm h), ne_of_gt⟩
  change _ ↔ ∃ f : Config n → ℝ, 0 < FiniteProbability.variance (gibbsMass β J) f ∧
    r = (expectedSiteVariance β J f / n) / FiniteProbability.variance (gibbsMass β J) f
  simp only [Set.mem_image, Set.mem_ofPred_eq, weightedVariance_eq _ _ hsum, hpos,
    average_form hn β J, eq_comm]

/-- **Rate-one versus one-step SK gap.** For `0 < n`, the rate-one-per-site gap is `n` times
 the gap of the uniformly averaged site updates. -/
theorem gaussianSKHeatBath_continuousGap_eq_mul_discreteGap (J : Disorder n) :
    (gaussianSKHeatBath n hn β).continuousGap J =
      (n : ℝ) * (gaussianSKHeatBath n hn β).discreteGap J := by rfl

/-- **Rayleigh quotient for the continuous SK gap.** The numerator sums the Gibbs-expected
site variances, and the real infimum is over observables of strictly positive Gibbs variance. -/
theorem gaussianSKHeatBath_continuousGap_eq (J : Disorder n) :
    (gaussianSKHeatBath n hn β).continuousGap J = sInf {r : ℝ | ∃ f : Config n → ℝ,
      0 < FiniteProbability.variance ((gaussianSKHeatBath n hn β).gibbs J) f ∧
      r = (∑ i, FiniteProbability.expectation ((gaussianSKHeatBath n hn β).gibbs J)
        ((gaussianSKHeatBath n hn β).conditionalVariance J i f)) /
        FiniteProbability.variance ((gaussianSKHeatBath n hn β).gibbs J) f} := by
  rw [gaussianSKHeatBath_continuousGap_eq_mul_discreteGap, gaussianSKHeatBath_discreteGap_eq]
  change (n : ℝ) * sInf {r : ℝ | ∃ f : Config n → ℝ,
      0 < FiniteProbability.variance (gibbsMass β J) f ∧
      r = (expectedSiteVariance β J f / n) / FiniteProbability.variance (gibbsMass β J) f} = _
  let s : Set ℝ := {r | ∃ f : Config n → ℝ,
    0 < FiniteProbability.variance (gibbsMass β J) f ∧
    r = (expectedSiteVariance β J f / n) / FiniteProbability.variance (gibbsMass β J) f}
  change (n : ℝ) * sInf s = _
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let scale := OrderIso.mulLeft₀ (n : ℝ) hn'
  have himage : scale '' s = {r : ℝ | ∃ f : Config n → ℝ,
      0 < FiniteProbability.variance (gibbsMass β J) f ∧
      r = expectedSiteVariance β J f / FiniteProbability.variance (gibbsMass β J) f} := by
    ext r
    have cancel (f : Config n → ℝ) :
        scale ((expectedSiteVariance β J f / n) / FiniteProbability.variance (gibbsMass β J) f) =
          expectedSiteVariance β J f / FiniteProbability.variance (gibbsMass β J) f := by
      change (n : ℝ) * (_ / n / _) = _
      rw [← mul_div_assoc]
      congr 1
      field_simp
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, cancel f⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, cancel f⟩
  change scale (sInf s) = sInf {r : ℝ | ∃ f : Config n → ℝ,
    0 < FiniteProbability.variance (gibbsMass β J) f ∧
    r = expectedSiteVariance β J f / FiniteProbability.variance (gibbsMass β J) f}
  rw [← himage]
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs, Real.sInf_empty, scale]
  · apply scale.map_csInf' hs
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    refine div_nonneg (div_nonneg ?_ hn'.le) hf.le
    unfold expectedSiteVariance FiniteProbability.expectation
    exact sum_nonneg fun i _ => sum_nonneg fun x _ => mul_nonneg
      (Real.softmax_pos _ x).le (FiniteProbability.variance_nonneg (siteUpdate_nonneg β J i x) f)

/-- **Scaling realized couplings.** Replacing `J` by `cJ` multiplies its energy and local field
by `c`. The Gibbs weights and site transitions at inverse temperature `β` for `cJ` are therefore
the same as those at inverse temperature `βc` for `J`. -/
theorem gaussianSKHeatBath_scale (J : Disorder n) (c : ℝ) :
    (∀ x, (gaussianSKHeatBath n hn β).energy (c • J) x =
      c * (gaussianSKHeatBath n hn β).energy J x) ∧
    (∀ x i, (gaussianSKHeatBath n hn β).localField (c • J) x i =
      c * (gaussianSKHeatBath n hn β).localField J x i) ∧
    (gaussianSKHeatBath n hn β).gibbs (c • J) = (gaussianSKHeatBath n hn (β * c)).gibbs J ∧
    (gaussianSKHeatBath n hn β).siteKernel (c • J) =
      (gaussianSKHeatBath n hn (β * c)).siteKernel J := by
  have hu (i j : Fin n) : upper (c • J) i j = c * upper J i j := by
    by_cases h : i < j <;> simp [upper, h]
  have hE (x : Config n) : energySum (c • J) x = c * energySum J x := by
    simp [energySum, mul_sum, hu, mul_assoc]
  have hF (x : Config n) (i : Fin n) : fieldSum (c • J) x i = c * fieldSum J x i := by
    simp only [fieldSum, symCoupling, hu, mul_sum, ← mul_add, mul_assoc]
  refine ⟨hE, hF, ?_, ?_⟩
  · simp [gaussianSKHeatBath, gibbsMass, hE, mul_assoc]
  · change siteUpdate β (c • J) = siteUpdate (β * c) J
    ext i x y
    simp only [siteUpdate, Matrix.of_apply, hF]
    congr 3
    funext b
    ring

end MathlibExt.Probability.SherringtonKirkpatrick
