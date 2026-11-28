/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSFolded
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Simulation-based composite likelihood of the site frequency spectrum

Excoffier, Dupanloup, Huerta-Sánchez, Sousa and Foll, *Robust Demographic Inference from
Genomic and SNP Data* (2013), Methods, equations (1)–(4),
<https://doi.org/10.1371/journal.pgen.1003905>.
At fixed demographic parameters, `t k i` is the total length of branches on simulated tree `k`
compatible with segregating derived-count class `i`. For one population the classes are
`1, …, n-1`; for two they are segregating count pairs, including differences fixed between
populations but excluding the two globally monomorphic corners. Lengths are in generations
when the mutation rate is per site per generation. `Fin (z + 1)` indexes a nonempty batch.

The raw estimator pools lengths before dividing; it does not average tree-wise fractions or
apply the paper's numerical floor for unobserved classes. On a given tree the Poisson
no-mutation probability is `exp (-(μ * T))`. Uniformly averaging this conditional probability
is a marginalization step, distinct from substituting the mean tree length into the exponential.
The composite model allocates the remaining mass in proportion to pooled class lengths. This
allocation has the correct first-order slope at zero mutation rate; it is not asserted to be
an exact finite-rate mixture of class probabilities. The product over observed counts omits
the data-only multinomial coefficient and does not assert independence of linked sites.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent.SiteFrequencySpectrum

namespace Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood

/-- Total length of a genealogy partitioned by its segregating frequency classes. -/
def treeLength {ι : Type*} [Fintype ι] (t : ι → ℝ) : ℝ := ∑ i, t i

/-- For a single-population block history, summing the unfolded frequency classes gives the
usual tree length: epoch `k` contributes the lengths of its `k` contemporaneous branches. -/
theorem treeLength_sfsLength (n : ℕ) (ps : List (List ℕ)) (T : ℕ → ℝ)
    (hpos : ∀ k ∈ Icc 2 n, ∀ x ∈ ps.getD (n - k) [], 1 ≤ x)
    (hsum : ∀ k ∈ Icc 2 n, (ps.getD (n - k) []).sum = n)
    (hlen : ∀ k ∈ Icc 2 n, (ps.getD (n - k) []).length = k) :
    treeLength (fun i : ↥(Ico 1 n) => sfsLength n i ps T) = ∑ k ∈ Icc 2 n, (k : ℝ) * T k := by
  rw [treeLength, sum_coe_sort (Ico 1 n) (fun i => sfsLength n i ps T)]
  exact sum_sum_count_mul_eq_sum_mul ps T hpos hsum hlen

/-- Equation (2): fraction of all simulated branch length belonging to class `i`.
At zero pooled length this is zero in each class, not a conditional probability law. -/
def pooledFraction {ι : Type*} [Fintype ι] {z : ℕ} (t : Fin (z + 1) → ι → ℝ) (i : ι) : ℝ :=
  (∑ k, t k i) / ∑ k, treeLength (t k)

/-- At the uniform empirical genealogy law, the ratio of mean lengths in (1) is exactly the
ratio of pooled lengths in (2). This identity does not assert unbiasedness or convergence. -/
theorem pooledFraction_eq_ratio_of_means {ι : Type*} [Fintype ι] {z : ℕ}
    (t : Fin (z + 1) → ι → ℝ) (i : ι) :
    pooledFraction t i = (𝔼 k, t k i) / (𝔼 k, treeLength (t k)) := by
  simp only [pooledFraction, Fintype.expect_eq_sum_div_card]
  rw [div_div_div_cancel_right₀ (by positivity : (Fintype.card (Fin (z + 1)) : ℝ) ≠ 0)]

/-- Equation (1) at a fixed demographic law `P`: the ratios of expected class lengths sum to
one if the class lengths are integrable and the expected total length is positive. -/
theorem sum_expected_length_ratios {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (t : Ω → ι → ℝ) (ht : ∀ i, Integrable (fun ω => t ω i) P)
    (hT : 0 < ∫ ω, treeLength (t ω) ∂P) :
    (∑ i, (∫ ω, t ω i ∂P) / (∫ ω, treeLength (t ω) ∂P)) = 1 := by
  rw [← sum_div, ← integral_finsetSum univ (fun i _ => ht i)]
  exact div_self hT.ne'

/-- The raw simulated fraction is nonnegative for nonnegative branch lengths. -/
theorem pooledFraction_nonneg {ι : Type*} [Fintype ι] {z : ℕ} {t : Fin (z + 1) → ι → ℝ}
    (ht : ∀ k i, 0 ≤ t k i) (i : ι) : 0 ≤ pooledFraction t i :=
  div_nonneg (sum_nonneg fun k _ => ht k i)
    (sum_nonneg fun k _ => sum_nonneg fun j _ => ht k j)

/-- With positive pooled length the raw simulated fractions sum to one. -/
theorem sum_pooledFraction {ι : Type*} [Fintype ι] {z : ℕ} (t : Fin (z + 1) → ι → ℝ)
    (hT : 0 < ∑ k, treeLength (t k)) : (∑ i, pooledFraction t i) = 1 := by
  simp only [pooledFraction, ← sum_div]
  rw [sum_comm]
  exact div_self hT.ne'

/-- With zero pooled length every raw fraction is zero. This sentinel is not a probability
conditional on observing a polymorphism. -/
theorem pooledFraction_of_zero_length {ι : Type*} [Fintype ι] {z : ℕ}
    (t : Fin (z + 1) → ι → ℝ) (hT : ∑ k, treeLength (t k) = 0) (i : ι) :
    pooledFraction t i = 0 := by simp [pooledFraction, hT]

/-- Marginalizing the fixed-tree Poisson count over a random genealogy gives the integral
of the exponential, with no finite-mean-length hypothesis. Here `P` is the genealogy law
and `T` its measurable nonnegative total branch length. -/
theorem poissonMixture_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : ℝ≥0) (T : Ω → ℝ≥0) (hT : Measurable T) :
    ((ProbabilityTheory.poissonMeasureKernel.comap (fun ω => μ * T ω)
      (measurable_const.mul hT)) ∘ₘ P).real {0} = ∫ ω, Real.exp (-(μ * (T ω : ℝ))) ∂P := by
  let K := ProbabilityTheory.poissonMeasureKernel.comap (fun ω => μ * T ω) (measurable_const.mul hT)
  have hs : MeasurableSet ({0} : Set ℕ) := measurableSet_singleton _
  change (K ∘ₘ P).real {0} = _
  rw [measureReal_def, Measure.bind_apply hs K.aemeasurable,
    ← integral_toReal (K.measurable_coe hs).aemeasurable (ae_of_all _ fun ω => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with ω
  change (K ω).real {0} = _
  simp [K, ProbabilityTheory.Kernel.comap_apply, ProbabilityTheory.poissonMeasureKernel_apply,
    ProbabilityTheory.poissonMeasure_real_singleton]

/-- Uniform empirical marginal of the fixed-tree no-mutation probability. The formula
extends to real `μ` for differentiation; its probability interpretation requires `μ ≥ 0`
and nonnegative tree lengths. -/
def meanNoMutation {z : ℕ} (μ : ℝ) (T : Fin (z + 1) → ℝ) : ℝ :=
  𝔼 k, Real.exp (-(μ * T k))

/-- Averaging the zero atoms of the fixed-tree Poisson laws gives `meanNoMutation`.
No independence assumption on the simulated trees or on observed sites is needed. -/
theorem meanNoMutation_eq_mean_poisson_zero {z : ℕ} (μ : ℝ≥0) (T : Fin (z + 1) → ℝ≥0) :
    meanNoMutation μ (fun k => T k) =
      𝔼 k, (ProbabilityTheory.poissonMeasure (μ * T k)).real {0} := by
  simp [meanNoMutation, ProbabilityTheory.poissonMeasure_real_singleton]

/-- The empirical no-mutation probability is positive and at most one at biological rates
and tree lengths, including zero. -/
theorem meanNoMutation_mem_Ioc {z : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) {T : Fin (z + 1) → ℝ}
    (hT : ∀ k, 0 ≤ T k) : meanNoMutation μ T ∈ Set.Ioc 0 1 :=
  ⟨expect_pos (fun _ _ => Real.exp_pos _) univ_nonempty,
    expect_le univ_nonempty fun k _ =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hμ (hT k)))⟩

/-- Substituting the mean length in the exponential underestimates (or equals) the empirical
marginal. This is Jensen's inequality, not the fixed-tree formula of the source. -/
theorem exp_mean_le_meanNoMutation {z : ℕ} (μ : ℝ) (T : Fin (z + 1) → ℝ) :
    Real.exp (-(μ * 𝔼 k, T k)) ≤ meanNoMutation μ T := by
  let w := (Fintype.card (Fin (z + 1)) : ℝ)⁻¹
  have hw : 0 < w := by dsimp [w]; positivity
  have hs : ∑ _k : Fin (z + 1), w = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, w]
    exact mul_inv_cancel₀ (by positivity)
  have h := convexOn_exp.map_sum_le (t := univ) (p := fun k => -(μ * T k))
    (fun _ _ => hw.le) hs (fun _ _ => Set.mem_univ _)
  simpa only [meanNoMutation, Fintype.expect_eq_sum_div_card, smul_eq_mul, ← mul_sum,
    sum_neg_distrib, div_eq_inv_mul, w, mul_neg, mul_left_comm _ μ] using h

/-- Working SFS cell masses: `none` is monomorphic, and `some i` receives the remaining mass
in proportion to its pooled compatible branch length. -/
def cellMass {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ) (t : Fin (z + 1) → ι → ℝ) :
    Option ι → ℝ
  | none => q
  | some i => (1 - q) * pooledFraction t i

/-- Biological lengths and a monomorphic probability between zero and one give nonnegative
working cell masses, even when the pooled length vanishes. -/
theorem cellMass_nonneg {ι : Type*} [Fintype ι] {z : ℕ} {t : Fin (z + 1) → ι → ℝ}
    (ht : ∀ k i, 0 ≤ t k i) {q : ℝ} (hq : q ∈ Set.Icc 0 1) (a : Option ι) :
    0 ≤ cellMass q t a := by
  cases a with
  | none => exact hq.1
  | some i => exact mul_nonneg (sub_nonneg.mpr hq.2) (pooledFraction_nonneg ht i)

/-- The monomorphic cell and the segregating cells exhaust the mass when the pooled length
is positive. This normalization does not use a joint law for sites. -/
theorem sum_cellMass {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ) (t : Fin (z + 1) → ι → ℝ)
    (hT : 0 < ∑ k, treeLength (t k)) : (∑ a, cellMass q t a) = 1 := by
  rw [Fintype.sum_option]
  simp only [cellMass, ← mul_sum, sum_pooledFraction t hT, mul_one, add_sub_cancel]

private theorem hasDerivAt_meanNoMutation_zero {z : ℕ} (T : Fin (z + 1) → ℝ) :
    HasDerivAt (fun μ => meanNoMutation μ T) (-(𝔼 k, T k)) 0 := by
  have h (k : Fin (z + 1)) :
      HasDerivAt (fun μ : ℝ => Real.exp (-(μ * T k))) (-T k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (T k)).neg.exp)
  simpa only [meanNoMutation, Fintype.expect_eq_sum_div_card, ← neg_div, sum_neg_distrib] using
    (HasDerivAt.fun_sum (u := univ) (fun k _ => h k)).div_const (Fintype.card (Fin (z + 1)) : ℝ)

/-- First-order meaning of the working allocation: at zero mutation rate the slope of the
class-`i` mass is the empirical mean length of branches compatible with `i`. This is an
exact derivative of the model, not a finite-rate law for class assignments. -/
theorem hasDerivAt_cellMass_zero {ι : Type*} [Fintype ι] {z : ℕ} (t : Fin (z + 1) → ι → ℝ)
    (hT : 0 < ∑ k, treeLength (t k)) (i : ι) :
    HasDerivAt (fun μ => cellMass (meanNoMutation μ (fun k => treeLength (t k))) t (some i))
      (𝔼 k, t k i) 0 := by
  have h := ((hasDerivAt_meanNoMutation_zero (fun k => treeLength (t k))).const_sub 1).mul_const
    (pooledFraction t i)
  convert h using 1
  · rfl
  · simp only [neg_neg, pooledFraction, Fintype.expect_eq_sum_div_card]
    field_simp [hT.ne']

/-- Composite likelihood kernel of observed counts (up to a count-only coefficient).
The `none` count is the number of monomorphic sites; hence no truncated subtraction can
silently turn inconsistent `L < S` counts into valid data. -/
def compositeLikelihood {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ) (t : Fin (z + 1) → ι → ℝ)
    (m : Option ι → ℕ) : ℝ := ∏ a, cellMass q t a ^ m a

/-- Equations (3)–(4): factoring the product over cells separates the monomorphic count
`L - S` (recorded as `m none`) and the total segregating count `S` from the conditional
spectrum. The same identity applies to a finite subtype of segregating joint count pairs. -/
theorem compositeLikelihood_factorization {ι : Type*} [Fintype ι] {z : ℕ} (q : ℝ)
    (t : Fin (z + 1) → ι → ℝ) (m : Option ι → ℕ) :
    compositeLikelihood q t m = q ^ m none * (1 - q) ^ (∑ i, m (some i)) *
      ∏ i, pooledFraction t i ^ m (some i) := by
  rw [compositeLikelihood, Fintype.prod_option]
  simp only [cellMass, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc]

end Domains.Biology.PopulationGenetics.Coalescent.SFSCompositeLikelihood
