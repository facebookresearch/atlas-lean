/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SpinGlass.SKHeatBathData
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.FiniteProbability

import MathlibExt.Analysis.SpecialFunctions.LogSumExp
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

open Finset MeasureTheory ProbabilityTheory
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
  discreteGap J := sInf {r : ℝ | ∃ f : Config n → ℝ,
    0 < FiniteProbability.variance (gibbsMass β J) f ∧
    r = (expectedSiteVariance β J f / n) / FiniteProbability.variance (gibbsMass β J) f}
  continuousGap J := sInf {r : ℝ | ∃ f : Config n → ℝ,
    0 < FiniteProbability.variance (gibbsMass β J) f ∧
    r = expectedSiteVariance β J f / FiniteProbability.variance (gibbsMass β J) f}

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
        FiniteProbability.variance ((gaussianSKHeatBath n hn β).gibbs J) f} := by rfl

/-- **Rayleigh quotient for the continuous SK gap.** The numerator sums the Gibbs-expected
site variances, and the real infimum is over observables of strictly positive Gibbs variance. -/
theorem gaussianSKHeatBath_continuousGap_eq (J : Disorder n) :
    (gaussianSKHeatBath n hn β).continuousGap J = sInf {r : ℝ | ∃ f : Config n → ℝ,
      0 < FiniteProbability.variance ((gaussianSKHeatBath n hn β).gibbs J) f ∧
      r = (∑ i, FiniteProbability.expectation ((gaussianSKHeatBath n hn β).gibbs J)
        ((gaussianSKHeatBath n hn β).conditionalVariance J i f)) /
        FiniteProbability.variance ((gaussianSKHeatBath n hn β).gibbs J) f} := by rfl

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
