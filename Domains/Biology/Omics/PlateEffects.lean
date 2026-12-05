/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.Pseudobulk
public import Mathlib.Probability.CondVar
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Plate effects, within-plate correlation and summation over cells

In plate-based single-cell RNA sequencing all cells of a plate come from one population, and a
gene- and plate-specific effect multiplies the expected count of every cell of the plate. Lun and
Marioni model the count `Y_j` of one gene in cell `j` of plate `k` of one group by

`E (Y_j | δ, θ) = δ_k θ_j c`,

with independent plate effects `δ_k > 0` of mean `1` and variance `v`, independent cell biases
`θ_j > 0` of mean `1`, independent of the plate effects, and counts conditionally independent given
all the effects; `c` is the expected count of the gene in the group. This file assumes less than
that model: it keeps conditional means and a factorization of conditional second moments, and
derives, at the level of first and second moments, what the shared plate effect does to the counts
and what summing the counts of each plate does. It does not formalize the source's statement as a
whole.

## Model

`IsPlateEffectModel m μ plate δ θ Y c v` states the model for one gene and one group. The
conditioning σ-algebra `m` carries the full effects (every `δ k` and every `θ j` is
`m`-measurable): the conditional statements are given all the effects at once, not only the own
plate's. The structure does not assume the source's conditional independence: it assumes, for
distinct cells, only the factorization `E (Y_j Y_j' | m) = E (Y_j | m) E (Y_j' | m)`. Independence
of plate sums is a statement about laws, not moments, and is not derived from the structure: the
generic lemmas `iIndepFun_plateSum` and `indepFun_count_of_iIndepFun_block` take independence of
the plate blocks of values as an extra hypothesis.

## Main results

* Within-plate correlation: `covariance_count_samePlate` (`cov (Y_j, Y_j') = c² v` for distinct
  cells of one plate), `covariance_count_samePlate_pos_iff` (for `v > 0` it is positive exactly
  when `c ≠ 0`), `covariance_count_otherPlate` (cells of different plates are uncorrelated),
  `not_indepFun_samePlate` (for `c ≠ 0` and `v ≠ 0`, two distinct cells of one plate are not
  independent).
* Pseudo-replication: `sum_variance_lt_variance_sum_count` (in any design, for `c ≠ 0`, `v > 0`
  and a set of cells containing two distinct cells of one plate, the variance of their total exceeds
  the sum of the cell variances); `isRandomIntercept`, `pseudoreplication` and
  `covariance_pseudobulk` (a balanced design with at least one plate, at least one cell per plate
  and a common cell variance is a random-intercept model of `Domains.Biology.Omics.Pseudobulk`;
  with at least two cells per plate, `c ≠ 0` and `v > 0`, the variance of the group's cell-level
  mean exceeds the value for independent cells; plate means are uncorrelated).
* Plate sums: `integral_plateSum` (`E Z_k = n_k c`), `covariance_plateSum_of_ne` (plate sums of
  different plates are uncorrelated), `integral_plateSum_div` (for a nonempty plate whose ratio is
  integrable, a plate sum divided by the sum `∑ θ_j` of the latent cell biases of the plate, which
  is positive almost surely, has expectation `c`; this divisor is a latent quantity of the model,
  not an observed library size).
* Under separately assumed block independence: `iIndepFun_plateSum` and
  `indepFun_count_of_iIndepFun_block` (generic lemmas: if the plate blocks of values are
  independent, so are the plate sums and two values on different plates). Block independence is a
  hypothesis of these lemmas, not a consequence of `IsPlateEffectModel`.
* Fold changes: `log_ratio_integral_plateSum` and `log_ratio_integral_plateSum_div` (for nonempty
  plates, and integrable ratios for the second, the log-ratio between two groups of the expected
  plate sums, normalized by cell numbers or divided by the latent bias sums, equals that of the
  expected cell counts). These are logarithms of ratios of means, not expectations of logarithms.
* Conditional versus unconditional variability: `condVar_sum_count` (conditional variances of
  cells add), `condVar_sum_count_of_negBinomial` (cells of plate `k` with the negative binomial
  mean–variance relation of dispersion `φ` have a sum of conditional variance
  `c δ_k ∑ θ_j + φ (c δ_k)² ∑ θ_j²`) and `condCV2_sum_count_of_negBinomial` (for `n ≥ 1` such cells
  with biases `θ_j = 1`, mean `a = c δ_k` and `c ≠ 0`, the sum has conditional variance
  `n a + n φ a²` and conditional squared coefficient of variation `1 / (n a) + φ / n`),
  `tendsto_condCV2` (the closed-form expression tends to `0` as `n → ∞`, a limit of the formula,
  not of a sequence of models), against `variance_sum_count` and
  `mul_sq_integral_le_variance_plateSum` (the unconditional variance of a plate sum is
  `E Var (Z | m) + c² (v n² + (1 + v) ∑ Var θ_j)`, at least `v (E Z)²` for every `n`).
* `exists_cellScale_iff`: for fixed reals with `d₁ ≠ 0`, `t ≠ 0`, `μ₁ ≠ 0` and `μ₂ ≠ 0`, a single
  factor `s` with `s (d₁ t μ₁) = t μ₁` and `s (d₂ t μ₂) = t μ₂` exists exactly when `d₁ = d₂`, an
  algebraic statement about these values.

## Source

A. T. L. Lun and J. C. Marioni, *Overcoming confounding plate effects in differential expression
analyses of single-cell RNA-seq data*, Biostatistics 18(3) (2017),
<https://doi.org/10.1093/biostatistics/kxw055>: Section 2.1 (the model), Section 2.3
(dependence of cells of one plate), Sections 3.1–3.2 (summation, independence of plate sums,
unchanged fold change, the variance of sums of NB counts), and Section 3 of the supplementary
material (the decomposition of the variance of a plate sum into conditional and plate terms). The
covariance `c² v` is the computation the model implies; the paper states the dependence
qualitatively.

## Implementation notes

* Only first and second moments of the counts are used; no conditional law is assumed, and the
  negative binomial clause uses only its mean–variance relation.
* Positivity of the effects is used where the results need it: for the division by the latent
  bias sum and for the conditional coefficient of variation. A positive within-plate covariance
  needs `c ≠ 0` besides `v > 0`.
* Conditional independence and independence across plates are not derived: the structure assumes a
  factorization of conditional moments, and block independence is a hypothesis of the generic
  lemmas that use it.
* Reuse: `Domains.Biology.Omics.Pseudobulk` (`IsRandomIntercept`, `variance_cellMean`,
  `naiveVar_lt_trueVar`, `covariance_pseudobulk`), and from Mathlib the conditional expectation
  and conditional variance API (`integral_condVar_add_variance_condExp`,
  `condExp_mul_of_stronglyMeasurable_right`, `condExp_finsetSum`), `covariance_fun_sum_fun_sum'`
  and independence of products and sums of independent families.
* Not covered: joint conditional independence and a conditional law of the counts, independence
  across plates as a consequence of the model, the simulations and error rates of the paper, and the
  variant of the expansion with one bias shared by two cells.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Omics.PlateEffects

open MeasureTheory ProbabilityTheory Finset Filter Topology

/-! ### The model -/

/-- The plate-effect model of Lun and Marioni for one gene in one biological group, at the level of
conditional first and second moments. Cells `j : ι` lie on plates `plate j : κ`; `δ k` is the
gene-specific effect of plate `k`, `θ j` the bias of cell `j` and `Y j` its count; `c` is the
expected count of the gene in the group and `v` the variance of the plate effect. The
sub-σ-algebra `m` carries the full effects: every `δ k` and every `θ j` is `m`-measurable, and the
conditional statements are given `m`, typically the σ-algebra generated by all plate effects and
all cell biases together. The fields say:

* the effects `δ k` (`k : κ`) and `θ j` (`j : ι`) are mutually independent, positive almost
  surely and square integrable, with `E δ k = 1`, `Var δ k = v` and `E θ j = 1`;
* every count is square integrable, with `E (Y j | m) = δ (plate j) θ j c`;
* for distinct cells `j ≠ j'`, the conditional moments factor,
  `E (Y j Y j' | m) = E (Y j | m) E (Y j' | m)`. The source assumes conditional independence of the
  counts given the effects; this structure assumes only the factorization.

Nothing is assumed about the conditional law beyond these moments, and no independence across
plates of the counts is assumed or derived. -/
structure IsPlateEffectModel {Ω ι κ : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (plate : ι → κ)
    (δ : κ → Ω → ℝ) (θ : ι → Ω → ℝ) (Y : ι → Ω → ℝ) (c v : ℝ) : Prop where
  le : m ≤ mΩ
  stronglyMeasurable_plateEffect : ∀ k, StronglyMeasurable[m] (δ k)
  stronglyMeasurable_cellBias : ∀ j, StronglyMeasurable[m] (θ j)
  iIndepFun_effects : iIndepFun (Sum.elim δ θ) μ
  plateEffect_pos : ∀ k, ∀ᵐ ω ∂μ, 0 < δ k ω
  cellBias_pos : ∀ j, ∀ᵐ ω ∂μ, 0 < θ j ω
  memLp_plateEffect : ∀ k, MemLp (δ k) 2 μ
  integral_plateEffect : ∀ k, ∫ ω, δ k ω ∂μ = 1
  variance_plateEffect : ∀ k, Var[δ k; μ] = v
  memLp_cellBias : ∀ j, MemLp (θ j) 2 μ
  integral_cellBias : ∀ j, ∫ ω, θ j ω ∂μ = 1
  memLp_count : ∀ j, MemLp (Y j) 2 μ
  condExp_count : ∀ j, μ[Y j | m] =ᵐ[μ] fun ω ↦ δ (plate j) ω * θ j ω * c
  condExp_mul_count : ∀ j j', j ≠ j' → μ[Y j * Y j' | m] =ᵐ[μ] μ[Y j | m] * μ[Y j' | m]

variable {Ω ι κ : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Plates -/

section Plates

variable [Fintype ι] [DecidableEq κ]

/-- The cells of plate `k`. -/
def plateCells (plate : ι → κ) (k : κ) : Finset ι := Finset.univ.filter fun j ↦ plate j = k

@[simp]
theorem mem_plateCells {plate : ι → κ} {k : κ} {j : ι} : j ∈ plateCells plate k ↔ plate j = k := by
  simp [plateCells]

/-- The plate sum `Z_k = ∑_{plate j = k} X_j` of a family of cell values `X`; for the counts it is
the plate's count sum, for the latent cell biases the plate's latent bias sum. -/
def plateSum (plate : ι → κ) (X : ι → Ω → ℝ) (k : κ) : Ω → ℝ :=
  fun ω ↦ ∑ j ∈ plateCells plate k, X j ω

/-- **Independent plate blocks give independent plate sums.** Generic: if the blocks of cell
values of the different plates are independent, so are the plate sums. Block independence is a
hypothesis of this lemma, not a consequence of `IsPlateEffectModel`, whose moment hypotheses give
only uncorrelated plate sums (`IsPlateEffectModel.covariance_plateSum_of_ne`). -/
theorem iIndepFun_plateSum {plate : ι → κ} {X : ι → Ω → ℝ}
    (hblock : iIndepFun (fun k ω (j : plateCells plate k) ↦ X j ω) μ) :
    iIndepFun (plateSum plate X) μ := by
  have := hblock.comp (fun k (x : plateCells plate k → ℝ) ↦ ∑ j, x j)
    (fun k ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  convert this using 1
  funext k ω
  simp only [plateSum, Function.comp_apply]
  exact (Finset.sum_coe_sort (plateCells plate k) fun j ↦ X j ω).symm

/-- **Values on different plates are independent** under the separate hypothesis that the plate
blocks of values are independent. -/
theorem indepFun_count_of_iIndepFun_block {plate : ι → κ} {X : ι → Ω → ℝ}
    (hblock : iIndepFun (fun k ω (j : plateCells plate k) ↦ X j ω) μ) {j j' : ι}
    (hp : plate j ≠ plate j') : IndepFun (X j) (X j') μ := by
  have hind := hblock.indepFun hp
  have := hind.comp (measurable_pi_apply (⟨j, mem_plateCells.2 rfl⟩ : plateCells plate (plate j)))
    (measurable_pi_apply (⟨j', mem_plateCells.2 rfl⟩ : plateCells plate (plate j')))
  exact this

end Plates

namespace IsPlateEffectModel

variable {plate : ι → κ} {δ : κ → Ω → ℝ} {θ : ι → Ω → ℝ} {Y : ι → Ω → ℝ} {c v : ℝ}

theorem measurable_effect (h : IsPlateEffectModel m μ plate δ θ Y c v) (i : κ ⊕ ι) :
    Measurable (Sum.elim δ θ i) := by
  cases i with
  | inl k => exact ((h.stronglyMeasurable_plateEffect k).mono h.le).measurable
  | inr j => exact ((h.stronglyMeasurable_cellBias j).mono h.le).measurable

theorem measurable_plateEffect (h : IsPlateEffectModel m μ plate δ θ Y c v) (k : κ) :
    Measurable (δ k) :=
  h.measurable_effect (Sum.inl k)

theorem measurable_cellBias (h : IsPlateEffectModel m μ plate δ θ Y c v) (j : ι) :
    Measurable (θ j) :=
  h.measurable_effect (Sum.inr j)

/-- The plate-effect variance is nonnegative as soon as there is a plate. -/
theorem plateVariance_nonneg (h : IsPlateEffectModel m μ plate δ θ Y c v) (k : κ) : 0 ≤ v :=
  h.variance_plateEffect k ▸ ProbabilityTheory.variance_nonneg _ _

variable [IsProbabilityMeasure μ]

/-- `E δ_k² = 1 + v`. -/
theorem integral_sq_plateEffect (h : IsPlateEffectModel m μ plate δ θ Y c v) (k : κ) :
    ∫ ω, δ k ω * δ k ω ∂μ = 1 + v := by
  have hv := variance_eq_sub (h.memLp_plateEffect k)
  rw [h.variance_plateEffect k, h.integral_plateEffect k] at hv
  simp only [Pi.pow_apply, sq] at hv
  linarith

omit [IsProbabilityMeasure μ] in
/-- A plate effect and a cell bias are independent with means `1`: `E (δ_k θ_j) = 1`. -/
theorem integral_plateEffect_mul_cellBias (h : IsPlateEffectModel m μ plate δ θ Y c v) (k : κ)
    (j : ι) : ∫ ω, δ k ω * θ j ω ∂μ = 1 := by
  have hind := h.iIndepFun_effects.indepFun (Sum.inl_ne_inr : (Sum.inl k : κ ⊕ ι) ≠ Sum.inr j)
  simp only [Sum.elim_inl, Sum.elim_inr] at hind
  rw [hind.integral_fun_mul_eq_mul_integral (h.measurable_plateEffect k).aestronglyMeasurable
    (h.measurable_cellBias j).aestronglyMeasurable, h.integral_plateEffect, h.integral_cellBias,
    one_mul]

/-- Every cell has expected count `c`: `E Y_j = E (E (Y_j | m)) = c E δ E θ = c`. -/
theorem integral_count (h : IsPlateEffectModel m μ plate δ θ Y c v) (j : ι) :
    ∫ ω, Y j ω ∂μ = c := by
  rw [← integral_condExp h.le, integral_congr_ae (h.condExp_count j)]
  simp_rw [mul_comm _ c]
  rw [integral_const_mul, h.integral_plateEffect_mul_cellBias, mul_one]

/-- `E (Y_j Y_j') = E (E (Y_j | m) E (Y_j' | m))` for distinct cells. -/
private theorem integral_count_mul (h : IsPlateEffectModel m μ plate δ θ Y c v) {j j' : ι}
    (hj : j ≠ j') :
    ∫ ω, (Y j * Y j') ω ∂μ
      = c ^ 2 * ∫ ω, (δ (plate j) * θ j) ω * (δ (plate j') * θ j') ω ∂μ := by
  rw [← integral_condExp h.le, integral_congr_ae (h.condExp_mul_count j j' hj),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h.condExp_count j, h.condExp_count j'] with ω h1 h2
  simp only [Pi.mul_apply, h1, h2]
  ring

/-! ### Within-plate correlation -/

/-- **Within-plate covariance.** Two distinct cells on the same plate have covariance `c² v`: the
conditional covariance given the full effects vanishes by the assumed factorization of conditional
moments, and the covariance of the conditional means is `c² (E δ² E θ_j E θ_j' - 1) = c² v`. -/
theorem covariance_count_samePlate (h : IsPlateEffectModel m μ plate δ θ Y c v) {j j' : ι}
    (hj : j ≠ j') (hp : plate j = plate j') : cov[Y j, Y j'; μ] = c ^ 2 * v := by
  rw [covariance_eq_sub (h.memLp_count j) (h.memLp_count j'), h.integral_count,
    h.integral_count, h.integral_count_mul hj, ← hp]
  have hind := h.iIndepFun_effects.indepFun_mul_mul h.measurable_effect
    (Sum.inl (plate j)) (Sum.inl (plate j)) (Sum.inr j) (Sum.inr j') (by simp) (by simp)
    (by simp) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr] at hind
  have h2 := h.iIndepFun_effects.indepFun
    (fun e ↦ hj (Sum.inr_injective e) : (Sum.inr j : κ ⊕ ι) ≠ Sum.inr j')
  simp only [Sum.elim_inr] at h2
  have hrw : ∀ ω, (δ (plate j) * θ j) ω * (δ (plate j) * θ j') ω
      = (δ (plate j) * δ (plate j)) ω * (θ j * θ j') ω := fun ω ↦ by
    simp only [Pi.mul_apply]; ring
  simp_rw [hrw]
  rw [hind.integral_fun_mul_eq_mul_integral
      ((h.measurable_plateEffect _).mul (h.measurable_plateEffect _)).aestronglyMeasurable
      ((h.measurable_cellBias _).mul (h.measurable_cellBias _)).aestronglyMeasurable]
  simp only [Pi.mul_apply]
  rw [h.integral_sq_plateEffect, h2.integral_fun_mul_eq_mul_integral
    (h.measurable_cellBias _).aestronglyMeasurable (h.measurable_cellBias _).aestronglyMeasurable,
    h.integral_cellBias, h.integral_cellBias]
  ring

/-- **Different plates are uncorrelated.** Cells on different plates have covariance `0`, by the
mutual independence of the effects and the assumed factorization of conditional moments. -/
theorem covariance_count_otherPlate (h : IsPlateEffectModel m μ plate δ θ Y c v) {j j' : ι}
    (hp : plate j ≠ plate j') : cov[Y j, Y j'; μ] = 0 := by
  have hj : j ≠ j' := fun e ↦ hp (congrArg plate e)
  rw [covariance_eq_sub (h.memLp_count j) (h.memLp_count j'), h.integral_count,
    h.integral_count, h.integral_count_mul hj]
  have hind := h.iIndepFun_effects.indepFun_mul_mul h.measurable_effect
    (Sum.inl (plate j)) (Sum.inr j) (Sum.inl (plate j')) (Sum.inr j')
    (fun e ↦ hp (Sum.inl_injective e)) (by simp) (by simp) (fun e ↦ hj (Sum.inr_injective e))
  simp only [Sum.elim_inl, Sum.elim_inr] at hind
  rw [hind.integral_fun_mul_eq_mul_integral
      ((h.measurable_plateEffect _).mul (h.measurable_cellBias _)).aestronglyMeasurable
      ((h.measurable_plateEffect _).mul (h.measurable_cellBias _)).aestronglyMeasurable]
  simp only [Pi.mul_apply]
  rw [h.integral_plateEffect_mul_cellBias, h.integral_plateEffect_mul_cellBias]
  ring

/-- **Treating cells as independent replicates understates the variance.** For any finite set of
cells, in any design, with `c ≠ 0`, `v > 0` and two distinct cells of the set on one plate, the
variance of their total count is strictly larger than the sum of the cell variances, the value for
uncorrelated cells. The proof expands the variance of the total into the covariances of
`covariance_count_samePlate` and `covariance_count_otherPlate`. -/
theorem sum_variance_lt_variance_sum_count (h : IsPlateEffectModel m μ plate δ θ Y c v)
    (hc : c ≠ 0) (hv : 0 < v) {s : Finset ι} {j₀ j₁ : ι} (h₀ : j₀ ∈ s) (h₁ : j₁ ∈ s)
    (hj : j₀ ≠ j₁) (hp : plate j₀ = plate j₁) :
    ∑ j ∈ s, Var[Y j; μ] < Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ] := by
  classical
  have hZ : MemLp (fun ω ↦ ∑ j ∈ s, Y j ω) 2 μ := memLp_finsetSum s fun j _ ↦ h.memLp_count j
  have hoff : ∀ j j', j ≠ j' → 0 ≤ cov[Y j, Y j'; μ] := fun j j' hne ↦ by
    by_cases hq : plate j = plate j'
    · rw [h.covariance_count_samePlate hne hq]; exact mul_nonneg (sq_nonneg c) hv.le
    · rw [h.covariance_count_otherPlate hq]
  rw [← covariance_self hZ.aemeasurable,
    covariance_fun_sum_fun_sum' (fun j _ ↦ h.memLp_count j) (fun j _ ↦ h.memLp_count j)]
  have hsplit : ∀ j ∈ s, ∑ j' ∈ s, cov[Y j, Y j'; μ]
      = Var[Y j; μ] + ∑ j' ∈ s.erase j, cov[Y j, Y j'; μ] := fun j hj ↦ by
    rw [← Finset.add_sum_erase s _ hj, covariance_self (h.memLp_count j).aemeasurable]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, lt_add_iff_pos_right]
  have hnn : ∀ j ∈ s, 0 ≤ ∑ j' ∈ s.erase j, cov[Y j, Y j'; μ] := fun j _ ↦
    Finset.sum_nonneg fun j' hj' ↦ hoff j j' (Finset.ne_of_mem_erase hj').symm
  have hpos : 0 < ∑ j' ∈ s.erase j₀, cov[Y j₀, Y j'; μ] := by
    have h1 : j₁ ∈ s.erase j₀ := Finset.mem_erase.2 ⟨hj.symm, h₁⟩
    have := Finset.single_le_sum (fun j' hj' ↦ hoff j₀ j' (Finset.ne_of_mem_erase hj').symm) h1
    rw [h.covariance_count_samePlate hj hp] at this
    have : 0 < c ^ 2 * v := by positivity
    linarith
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn h₀)

/-- With a nonzero plate-effect variance, the within-plate covariance is positive exactly when the
expected count `c` is nonzero: a gene with expected count `0` shows no within-plate correlation. -/
theorem covariance_count_samePlate_pos_iff (h : IsPlateEffectModel m μ plate δ θ Y c v)
    (hv : 0 < v) {j j' : ι} (hj : j ≠ j') (hp : plate j = plate j') :
    0 < cov[Y j, Y j'; μ] ↔ c ≠ 0 := by
  rw [h.covariance_count_samePlate hj hp]
  constructor
  · rintro hpos rfl
    simp at hpos
  · intro hc
    positivity

/-- **Cells on one plate are not independent replicates**: for a nonzero expected count and a
nonzero plate-effect variance, two distinct cells on the same plate are not independent. -/
theorem not_indepFun_samePlate (h : IsPlateEffectModel m μ plate δ θ Y c v) (hc : c ≠ 0)
    (hv : v ≠ 0) {j j' : ι} (hj : j ≠ j') (hp : plate j = plate j') :
    ¬ IndepFun (Y j) (Y j') μ := fun hind ↦ by
  have := hind.covariance_eq_zero (h.memLp_count j) (h.memLp_count j')
  rw [h.covariance_count_samePlate hj hp] at this
  exact mul_ne_zero (pow_ne_zero 2 hc) hv this

/-! ### Sums over cells of one plate -/

section CellSums

/-- The conditional mean of a sum of cells of plate `k` is `c δ_k` times the sum of their biases. -/
theorem condExp_sum_count (h : IsPlateEffectModel m μ plate δ θ Y c v) {s : Finset ι} {k : κ}
    (hs : ∀ j ∈ s, plate j = k) :
    μ[fun ω ↦ ∑ j ∈ s, Y j ω | m] =ᵐ[μ] fun ω ↦ c * (δ k ω * ∑ j ∈ s, θ j ω) := by
  have hfun : (fun ω ↦ ∑ j ∈ s, Y j ω) = ∑ j ∈ s, Y j := by
    funext ω; simp [Finset.sum_apply]
  rw [hfun]
  have hall : ∀ᵐ ω ∂μ, ∀ j : s, μ[Y j | m] ω = δ (plate j) ω * θ j ω * c :=
    ae_all_iff.2 fun j ↦ h.condExp_count j
  filter_upwards [condExp_finsetSum (fun j _ ↦ (h.memLp_count j).integrable one_le_two) m, hall]
    with ω h1 h2
  rw [h1, Finset.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h2 ⟨j, hj⟩, hs j hj]
  ring

omit [IsProbabilityMeasure μ] in
/-- The plate effect of plate `k` is independent of the total bias of any cells of plate `k`. -/
theorem indepFun_plateEffect_sum_cellBias (h : IsPlateEffectModel m μ plate δ θ Y c v)
    {s : Finset ι} (k : κ) : IndepFun (δ k) (fun ω ↦ ∑ j ∈ s, θ j ω) μ := by
  let t : Finset (κ ⊕ ι) := s.map ⟨Sum.inr, Sum.inr_injective⟩
  have hnot : (Sum.inl k : κ ⊕ ι) ∉ t := by simp [t]
  have hind := h.iIndepFun_effects.indepFun_finsetSum_of_notMem h.measurable_effect hnot
  have heq : (∑ i ∈ t, Sum.elim δ θ i) = fun ω ↦ ∑ j ∈ s, θ j ω := by
    funext ω; simp [t, Finset.sum_apply]
  rw [heq] at hind
  simpa using hind.symm

/-- The expected total bias of `n` cells is `n`. -/
theorem integral_sum_cellBias (h : IsPlateEffectModel m μ plate δ θ Y c v) (s : Finset ι) :
    ∫ ω, ∑ j ∈ s, θ j ω ∂μ = s.card := by
  rw [integral_finsetSum s fun j _ ↦ (h.memLp_cellBias j).integrable one_le_two]
  simp [h.integral_cellBias]

omit [IsProbabilityMeasure μ] in
/-- The variance of the total bias of `n` cells is the sum of their variances. -/
theorem variance_sum_cellBias (h : IsPlateEffectModel m μ plate δ θ Y c v) (s : Finset ι) :
    Var[fun ω ↦ ∑ j ∈ s, θ j ω; μ] = ∑ j ∈ s, Var[θ j; μ] := by
  have hfun : (fun ω ↦ ∑ j ∈ s, θ j ω) = ∑ j ∈ s, θ j := by
    funext ω; simp [Finset.sum_apply]
  rw [hfun]
  refine IndepFun.variance_sum (fun j _ ↦ h.memLp_cellBias j) fun j _ j' _ hj ↦ ?_
  simpa using h.iIndepFun_effects.indepFun
    (fun e ↦ hj (Sum.inr_injective e) : (Sum.inr j : κ ⊕ ι) ≠ Sum.inr j')

/-- **Law of total variance for a sum of cells of one plate.** For `n` cells of plate `k`,
`Var (∑ Y_j) = E (Var (∑ Y_j | m)) + c² (v n² + (1 + v) ∑ Var θ_j)`. The second term is the
variance of the conditional mean `c δ_k ∑ θ_j`; it contains `c² v n²`, which comes from the shared
plate effect and does not average out over the cells. -/
theorem variance_sum_count (h : IsPlateEffectModel m μ plate δ θ Y c v) {s : Finset ι} {k : κ}
    (hs : ∀ j ∈ s, plate j = k) :
    Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ]
      = ∫ ω, Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ | m] ω ∂μ
        + c ^ 2 * (v * s.card ^ 2 + (1 + v) * ∑ j ∈ s, Var[θ j; μ]) := by
  set S : Ω → ℝ := fun ω ↦ ∑ j ∈ s, θ j ω with hS
  have hZ : MemLp (fun ω ↦ ∑ j ∈ s, Y j ω) 2 μ := memLp_finsetSum s fun j _ ↦ h.memLp_count j
  have hSL : MemLp S 2 μ := memLp_finsetSum s fun j _ ↦ h.memLp_cellBias j
  have hSm : Measurable S := Finset.measurable_sum s fun j _ ↦ h.measurable_cellBias j
  rw [← integral_condVar_add_variance_condExp h.le hZ, variance_congr (h.condExp_sum_count hs),
    variance_const_mul]
  congr 2
  have hind := h.indepFun_plateEffect_sum_cellBias (s := s) k
  have hind2 := hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hδ2 : Integrable (fun ω ↦ δ k ω ^ 2) μ := (h.memLp_plateEffect k).integrable_sq
  have hS2 : Integrable (fun ω ↦ S ω ^ 2) μ := hSL.integrable_sq
  have hprod : MemLp (fun ω ↦ δ k ω * S ω) 2 μ := by
    refine (memLp_two_iff_integrable_sq
      ((h.measurable_plateEffect k).mul hSm).aestronglyMeasurable).2 ?_
    have := hind2.integrable_mul hδ2 hS2
    refine this.congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.mul_apply, Function.comp_apply, id]
    ring
  rw [variance_eq_sub hprod]
  have e1 : ∫ ω, ((fun ω ↦ δ k ω * S ω) ^ 2) ω ∂μ = (1 + v) * ∫ ω, S ω ^ 2 ∂μ := by
    have := hind2.integral_fun_mul_eq_mul_integral
      ((h.measurable_plateEffect k).pow_const 2).aestronglyMeasurable
      (hSm.pow_const 2).aestronglyMeasurable
    simp only [Function.comp_apply, id] at this
    rw [← h.integral_sq_plateEffect k]
    simp_rw [sq] at this ⊢
    simp only [Pi.mul_apply]
    rw [← this]
    congr 1; funext ω; ring
  have e2 : ∫ ω, δ k ω * S ω ∂μ = s.card := by
    rw [hind.integral_fun_mul_eq_mul_integral (h.measurable_plateEffect k).aestronglyMeasurable
      hSm.aestronglyMeasurable, h.integral_plateEffect, one_mul, h.integral_sum_cellBias]
  have e3 : ∫ ω, S ω ^ 2 ∂μ = s.card ^ 2 + ∑ j ∈ s, Var[θ j; μ] := by
    have := variance_eq_sub hSL
    rw [hS, h.variance_sum_cellBias, ← hS, h.integral_sum_cellBias] at this
    simp only [Pi.pow_apply] at this
    linarith
  rw [e1, e2, e3]
  ring

/-- **The shared plate effect does not average out.** For `n` cells of plate `k`,
`Var (∑ Y_j) ≥ c² v n²`: however many cells are summed, the unconditional variance of the sum
keeps the plate-to-plate term `v (E ∑ Y_j)²`. -/
theorem mul_sq_le_variance_sum_count (h : IsPlateEffectModel m μ plate δ θ Y c v)
    {s : Finset ι} {k : κ} (hs : ∀ j ∈ s, plate j = k) :
    c ^ 2 * v * s.card ^ 2 ≤ Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ] := by
  rw [h.variance_sum_count hs]
  have hv := h.plateVariance_nonneg k
  have h1 : 0 ≤ ∫ ω, Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ | m] ω ∂μ :=
    integral_nonneg_of_ae (condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _))
  have h2 : 0 ≤ ∑ j ∈ s, Var[θ j; μ] := Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _
  have : 0 ≤ c ^ 2 * ((1 + v) * ∑ j ∈ s, Var[θ j; μ]) := by positivity
  nlinarith

/-- Every cell has variance at least `c² v`. -/
theorem mul_le_variance_count (h : IsPlateEffectModel m μ plate δ θ Y c v) (j : ι) :
    c ^ 2 * v ≤ Var[Y j; μ] := by
  have := h.mul_sq_le_variance_sum_count (s := {j}) (k := plate j) (by simp)
  simpa using this

end CellSums

/-! ### Conditional variance of a sum of cells -/

section CondVar

/-- **Conditional variances add.** By the assumed factorization of conditional moments, distinct
cells are conditionally uncorrelated given the full effects, so the conditional variance of a sum
of cells is the sum of their conditional variances. -/
theorem condVar_sum_count (h : IsPlateEffectModel m μ plate δ θ Y c v) (s : Finset ι) :
    Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ | m] =ᵐ[μ] fun ω ↦ ∑ j ∈ s, Var[Y j; μ | m] ω := by
  classical
  have hZ : MemLp (fun ω ↦ ∑ j ∈ s, Y j ω) 2 μ := memLp_finsetSum s fun j _ ↦ h.memLp_count j
  have hint : ∀ j j', Integrable (Y j * Y j') μ := fun j j' ↦
    (h.memLp_count j).integrable_mul (h.memLp_count j')
  have hsq : (fun ω ↦ ∑ j ∈ s, Y j ω) ^ 2 = ∑ j ∈ s, ∑ j' ∈ s, Y j * Y j' := by
    funext ω; simp [Finset.sum_apply, sq, Finset.sum_mul_sum]
  have hfun : (fun ω ↦ ∑ j ∈ s, Y j ω) = ∑ j ∈ s, Y j := by
    funext ω; simp [Finset.sum_apply]
  have hA := condExp_finsetSum (μ := μ) (s := s) (f := fun j ↦ ∑ j' ∈ s, Y j * Y j')
    (fun j _ ↦ integrable_finsetSum' s fun j' _ ↦ hint j j') m
  have hB : ∀ᵐ ω ∂μ, ∀ j : s,
      μ[∑ j' ∈ s, Y j * Y j' | m] ω = ∑ j' ∈ s, μ[Y j * Y j' | m] ω := ae_all_iff.2 fun j ↦ by
    filter_upwards [condExp_finsetSum (fun j' _ ↦ hint j j') m] with ω hω
    rw [hω, Finset.sum_apply]
  have hC : ∀ᵐ ω ∂μ, ∀ p : s × s, (p.1 : ι) ≠ p.2 →
      μ[Y p.1 * Y p.2 | m] ω = μ[Y p.1 | m] ω * μ[Y p.2 | m] ω := ae_all_iff.2 fun p ↦ by
    by_cases hp : (p.1 : ι) = p.2
    · exact Eventually.of_forall fun ω hne ↦ absurd hp hne
    · filter_upwards [h.condExp_mul_count _ _ hp] with ω hω _
      simpa using hω
  have hD : ∀ᵐ ω ∂μ, ∀ j : s, Var[Y j; μ | m] ω = μ[Y j * Y j | m] ω - μ[Y j | m] ω ^ 2 :=
    ae_all_iff.2 fun j ↦ by
      filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp h.le (h.memLp_count j)] with ω hω
      rw [hω, ← sq]
      rfl
  have hE : μ[fun ω ↦ ∑ j ∈ s, Y j ω | m] =ᵐ[μ] ∑ j ∈ s, μ[Y j | m] := by
    rw [hfun]
    exact condExp_finsetSum (fun j _ ↦ (h.memLp_count j).integrable one_le_two) m
  filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp h.le hZ, hA, hB, hC, hD, hE]
    with ω h0 h1 h2 h3 h4 h5
  rw [hsq] at h0
  rw [h0, Pi.sub_apply, h1, Pi.pow_apply, h5, Finset.sum_apply, Finset.sum_apply]
  have key : ∀ j ∈ s, μ[∑ j' ∈ s, Y j * Y j' | m] ω
      - ∑ j' ∈ s, μ[Y j | m] ω * μ[Y j' | m] ω = Var[Y j; μ | m] ω := by
    intro j hj
    rw [h2 ⟨j, hj⟩, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j hj, h4 ⟨j, hj⟩, sq]
    intro j' hj' hne
    rw [h3 (⟨j, hj⟩, ⟨j', hj'⟩) (Ne.symm hne), sub_self]
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl key

/-- **Negative binomial cells.** If, given the full effects, each cell of plate `k` has the negative
binomial mean–variance relation `Var (Y_j | m) = λ_j + φ λ_j²` with `λ_j = c δ_k θ_j`, then the sum
of the cells has conditional variance `c δ_k ∑ θ_j + φ (c δ_k)² ∑ θ_j²`. -/
theorem condVar_sum_count_of_negBinomial (h : IsPlateEffectModel m μ plate δ θ Y c v)
    {s : Finset ι} {k : κ} (hs : ∀ j ∈ s, plate j = k) {φ : ℝ}
    (hnb : ∀ j ∈ s, Var[Y j; μ | m] =ᵐ[μ]
      fun ω ↦ δ (plate j) ω * θ j ω * c + φ * (δ (plate j) ω * θ j ω * c) ^ 2) :
    Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ | m] =ᵐ[μ]
      fun ω ↦ c * δ k ω * ∑ j ∈ s, θ j ω + φ * (c * δ k ω) ^ 2 * ∑ j ∈ s, θ j ω ^ 2 := by
  have hall : ∀ᵐ ω ∂μ, ∀ j : s, Var[Y j; μ | m] ω
      = δ (plate j) ω * θ j ω * c + φ * (δ (plate j) ω * θ j ω * c) ^ 2 :=
    ae_all_iff.2 fun j ↦ hnb j j.2
  filter_upwards [h.condVar_sum_count s, hall] with ω h1 h2
  rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h2 ⟨j, hj⟩, hs j hj]
  ring

/-- **Conditional coefficient of variation of a plate sum.** If, given the full effects, the `n ≥ 1`
cells of plate `k` have biases `θ_j = 1` and the negative binomial mean–variance relation with mean
`a = c δ_k` and dispersion `φ`, with `c ≠ 0`, then almost surely the sum of the cells has
conditional variance `n a + n φ a²`, conditional mean `n a` and conditional squared coefficient of
variation `1 / (n a) + φ / n`. This concerns conditional moments; the unconditional variance of
the sum is at least `v` times its squared mean `(n c)²` (`mul_sq_le_variance_sum_count`). -/
theorem condCV2_sum_count_of_negBinomial (h : IsPlateEffectModel m μ plate δ θ Y c v)
    {s : Finset ι} {k : κ} (hs : ∀ j ∈ s, plate j = k) (hne : s.Nonempty) (hc : c ≠ 0) {φ : ℝ}
    (hθ : ∀ j ∈ s, ∀ᵐ ω ∂μ, θ j ω = 1)
    (hnb : ∀ j ∈ s, Var[Y j; μ | m] =ᵐ[μ]
      fun ω ↦ δ (plate j) ω * θ j ω * c + φ * (δ (plate j) ω * θ j ω * c) ^ 2) :
    ∀ᵐ ω ∂μ, Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ | m] ω
        = s.card * (c * δ k ω) + s.card * φ * (c * δ k ω) ^ 2 ∧
      μ[fun ω ↦ ∑ j ∈ s, Y j ω | m] ω = s.card * (c * δ k ω) ∧
      Var[fun ω ↦ ∑ j ∈ s, Y j ω; μ | m] ω / (μ[fun ω ↦ ∑ j ∈ s, Y j ω | m] ω) ^ 2
        = 1 / (s.card * (c * δ k ω)) + φ / s.card := by
  have hθall : ∀ᵐ ω ∂μ, ∀ j : s, θ j ω = 1 := ae_all_iff.2 fun j ↦ hθ j j.2
  filter_upwards [h.condVar_sum_count_of_negBinomial hs hnb, h.condExp_sum_count hs, hθall,
    h.plateEffect_pos k] with ω h1 h2 h3 hδ
  have hsum1 : ∑ j ∈ s, θ j ω = s.card := by
    rw [Finset.sum_congr rfl fun j hj ↦ h3 ⟨j, hj⟩]; simp
  have hsum2 : ∑ j ∈ s, θ j ω ^ 2 = s.card := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [h3 ⟨j, hj⟩]]; simp
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have ha : c * δ k ω ≠ 0 := mul_ne_zero hc hδ.ne'
  refine ⟨by rw [h1, hsum1, hsum2]; ring, by rw [h2, hsum1]; ring, ?_⟩
  rw [h1, h2, hsum1, hsum2]
  field_simp

end CondVar

/-! ### Plate sums -/

section PlateSums

variable [Fintype ι] [DecidableEq κ]

/-- **Expected plate sum.** `E Z_k = n_k c`, with `n_k` the number of cells of plate `k`. -/
theorem integral_plateSum (h : IsPlateEffectModel m μ plate δ θ Y c v) (k : κ) :
    ∫ ω, plateSum plate Y k ω ∂μ = (plateCells plate k).card * c := by
  unfold plateSum
  rw [integral_finsetSum _ fun j _ ↦ (h.memLp_count j).integrable one_le_two]
  simp [h.integral_count]

/-- **Plate sums of different plates are uncorrelated.** -/
theorem covariance_plateSum_of_ne (h : IsPlateEffectModel m μ plate δ θ Y c v) {k k' : κ}
    (hk : k ≠ k') : cov[plateSum plate Y k, plateSum plate Y k'; μ] = 0 := by
  unfold plateSum
  rw [covariance_fun_sum_fun_sum' (fun j _ ↦ h.memLp_count j) (fun j _ ↦ h.memLp_count j)]
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun j' hj' ↦ ?_
  rw [mem_plateCells] at hj hj'
  exact h.covariance_count_otherPlate (by rw [hj, hj']; exact hk)

/-- **Unconditional plate variability.** The variance of a plate sum is at least
`v (E Z_k)² = c² v n_k²`, so, when `E Z_k ≠ 0` (that is, `c ≠ 0` and the plate is nonempty), the
squared coefficient of variation of the plate sum stays at least `v` however many cells the plate
has. -/
theorem mul_sq_integral_le_variance_plateSum (h : IsPlateEffectModel m μ plate δ θ Y c v)
    (k : κ) : v * (∫ ω, plateSum plate Y k ω ∂μ) ^ 2 ≤ Var[plateSum plate Y k; μ] := by
  rw [h.integral_plateSum]
  have := h.mul_sq_le_variance_sum_count (s := plateCells plate k) (k := k)
    fun j hj ↦ mem_plateCells.1 hj
  unfold plateSum
  linarith [show v * ((plateCells plate k).card * c) ^ 2
    = c ^ 2 * v * (plateCells plate k).card ^ 2 by ring]

/-- **Dividing a plate sum by its latent bias sum.** With the convention `x / 0 = 0`, for a
nonempty plate whose ratio of count sum to the sum `∑_{plate j = k} θ_j` of the latent cell biases
is integrable, `E (Z_k / ∑ θ_j) = c`. The divisor is positive almost surely, as every cell bias is;
it is the latent bias sum of the model, not an observed library-size estimate. -/
theorem integral_plateSum_div (h : IsPlateEffectModel m μ plate δ θ Y c v) {k : κ}
    (hne : (plateCells plate k).Nonempty)
    (hint : Integrable (fun ω ↦ plateSum plate Y k ω / plateSum plate θ k ω) μ) :
    ∫ ω, plateSum plate Y k ω / plateSum plate θ k ω ∂μ = c := by
  set S := plateSum plate θ k with hS
  have hSm : StronglyMeasurable[m] S := by
    have := Finset.stronglyMeasurable_sum (plateCells plate k)
      fun j _ ↦ h.stronglyMeasurable_cellBias j
    convert this using 1
    funext ω; simp [hS, plateSum, Finset.sum_apply]
  have hSinv : StronglyMeasurable[m] fun ω ↦ (S ω)⁻¹ := hSm.measurable.inv.stronglyMeasurable
  have hZ : Integrable (plateSum plate Y k) μ :=
    memLp_finsetSum _ (fun j _ ↦ h.memLp_count j) |>.integrable one_le_two
  have hfun : (fun ω ↦ plateSum plate Y k ω / S ω) = plateSum plate Y k * fun ω ↦ (S ω)⁻¹ := by
    funext ω; simp [div_eq_mul_inv]
  have hpos : ∀ᵐ ω ∂μ, 0 < S ω := by
    have hall : ∀ᵐ ω ∂μ, ∀ j : plateCells plate k, 0 < θ j ω :=
      ae_all_iff.2 fun j ↦ h.cellBias_pos j
    filter_upwards [hall] with ω hω
    exact Finset.sum_pos (fun j hj ↦ hω ⟨j, hj⟩) hne
  rw [hfun, ← integral_condExp h.le]
  rw [hfun] at hint
  have h1 := condExp_mul_of_stronglyMeasurable_right (m := m) hSinv hint hZ
  have h2 := h.condExp_sum_count (s := plateCells plate k) (k := k) fun j hj ↦ mem_plateCells.1 hj
  have h3 : μ[plateSum plate Y k * fun ω ↦ (S ω)⁻¹ | m] =ᵐ[μ] fun ω ↦ c * δ k ω := by
    filter_upwards [h1, h2, hpos] with ω e1 e2 e3
    have eS : S ω = ∑ j ∈ plateCells plate k, θ j ω := rfl
    rw [e1, Pi.mul_apply,
      show plateSum plate Y k = fun ω ↦ ∑ j ∈ plateCells plate k, Y j ω from rfl, e2, ← eS]
    field_simp
  rw [integral_congr_ae h3, integral_const_mul, h.integral_plateEffect, mul_one]

end PlateSums

/-! ### Fold changes between groups -/

section FoldChange

variable [Fintype ι] [DecidableEq κ] {Ω' ι' κ' : Type*} {m' mΩ' : MeasurableSpace Ω'}
  {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {plate' : ι' → κ'} {δ' : κ' → Ω' → ℝ}
  {θ' : ι' → Ω' → ℝ} {Y' : ι' → Ω' → ℝ} {c' v' : ℝ} [Fintype ι'] [DecidableEq κ']

/-- **Summation does not change the fold change.** For two groups, with expected counts `c` and
`c'`, the log-ratio of the cell-number-normalized expected plate sums of any two nonempty plates
equals the log-ratio of the expected cell counts. This is a ratio of scaled means; it is not a
statement about expectations of logarithms of counts. -/
theorem log_ratio_integral_plateSum (h : IsPlateEffectModel m μ plate δ θ Y c v)
    (h' : IsPlateEffectModel m' μ' plate' δ' θ' Y' c' v') {k : κ} {k' : κ'}
    (hk : (plateCells plate k).Nonempty) (hk' : (plateCells plate' k').Nonempty) (j : ι)
    (j' : ι') :
    Real.log (((∫ ω, plateSum plate Y k ω ∂μ) / (plateCells plate k).card) /
        ((∫ ω, plateSum plate' Y' k' ω ∂μ') / (plateCells plate' k').card))
      = Real.log ((∫ ω, Y j ω ∂μ) / ∫ ω, Y' j' ω ∂μ') := by
  have hn : ((plateCells plate k).card : ℝ) ≠ 0 := by exact_mod_cast hk.card_pos.ne'
  have hn' : ((plateCells plate' k').card : ℝ) ≠ 0 := by exact_mod_cast hk'.card_pos.ne'
  rw [h.integral_plateSum, h'.integral_plateSum, h.integral_count, h'.integral_count,
    mul_div_cancel_left₀ _ hn, mul_div_cancel_left₀ _ hn']

/-- **Dividing by the latent bias sum does not change the fold change either.** For two groups,
the log-ratio of the expected plate sums divided by their latent bias sums equals the log-ratio of
the expected cell counts, provided the ratios are integrable and the plates nonempty. This is a
ratio of means, not a statement about expectations of logarithms. -/
theorem log_ratio_integral_plateSum_div (h : IsPlateEffectModel m μ plate δ θ Y c v)
    (h' : IsPlateEffectModel m' μ' plate' δ' θ' Y' c' v') {k : κ} {k' : κ'}
    (hk : (plateCells plate k).Nonempty) (hk' : (plateCells plate' k').Nonempty)
    (hint : Integrable (fun ω ↦ plateSum plate Y k ω / plateSum plate θ k ω) μ)
    (hint' : Integrable (fun ω ↦ plateSum plate' Y' k' ω / plateSum plate' θ' k' ω) μ')
    (j : ι) (j' : ι') :
    Real.log ((∫ ω, plateSum plate Y k ω / plateSum plate θ k ω ∂μ) /
        ∫ ω, plateSum plate' Y' k' ω / plateSum plate' θ' k' ω ∂μ')
      = Real.log ((∫ ω, Y j ω ∂μ) / ∫ ω, Y' j' ω ∂μ') := by
  rw [h.integral_plateSum_div hk hint, h'.integral_plateSum_div hk' hint', h.integral_count,
    h'.integral_count]

end FoldChange

/-! ### Reuse of the random-intercept model -/

section RandomIntercept

open MathlibExt.Biology.Omics.Pseudobulk

variable {P S : Type*} {δ : P → Ω → ℝ} {θ Y : P × S → Ω → ℝ}

/-- **A balanced plate-effect design is a random-intercept model.** With cells indexed by
`(plate, slot)`, at least one plate, at least one slot and a common cell variance `s2`, the counts
have the random-intercept covariance of `Pseudobulk` with plate variance `σ_b² = c² v` and residual
variance `σ_e² = s2 - c² v ≥ 0`. -/
theorem isRandomIntercept [DecidableEq P] [DecidableEq S] [Nonempty P] [Nonempty S]
    (h : IsPlateEffectModel m μ Prod.fst δ θ Y c v) {s2 : ℝ} (hs2 : ∀ i, Var[Y i; μ] = s2) :
    IsRandomIntercept μ Y (c ^ 2 * v) (s2 - c ^ 2 * v) where
  donorVar_nonneg := mul_nonneg (sq_nonneg c) (h.plateVariance_nonneg (Classical.arbitrary P))
  residVar_nonneg := by
    obtain ⟨k⟩ := ‹Nonempty P›
    obtain ⟨t⟩ := ‹Nonempty S›
    have := h.mul_le_variance_count (k, t)
    rw [hs2] at this
    linarith
  memLp := h.memLp_count
  cov_eq i j := by
    simp only [riCov]
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (h.memLp_count i).aemeasurable, hs2]
      simp
    · by_cases hp : i.1 = j.1
      · rw [h.covariance_count_samePlate hij hp]
        simp [hp, hij]
      · rw [h.covariance_count_otherPlate hp]
        simp [hp, hij]

/-- **Pseudo-replication in the plate-effect model.** In a balanced design with `D ≥ 1` plates and
`n ≥ 2` cells per plate (`D` and `n` the numbers of elements of `P` and `S`), a common cell
variance `s2`, a nonzero expected count and a positive plate-effect variance, the variance of the
group's cell-level mean is `trueVar (c² v) (s2 - c² v) D n`, strictly larger than the value
`s2 / (D n)` that treating the cells as independent replicates gives. -/
theorem pseudoreplication [Fintype P] [Fintype S] [Nonempty P]
    (h : IsPlateEffectModel m μ Prod.fst δ θ Y c v) {s2 : ℝ} (hs2 : ∀ i, Var[Y i; μ] = s2)
    (hm : 2 ≤ Fintype.card S) (hc : c ≠ 0) (hv : 0 < v) :
    Var[cellMean Y; μ] = trueVar (c ^ 2 * v) (s2 - c ^ 2 * v) (Fintype.card P) (Fintype.card S) ∧
      s2 / (Fintype.card P * Fintype.card S) < Var[cellMean Y; μ] := by
  classical
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hri := h.isRandomIntercept hs2
  have hvar := variance_cellMean hri
  refine ⟨hvar, ?_⟩
  have hlt := naiveVar_lt_trueVar (s2 - c ^ 2 * v) (by positivity : 0 < c ^ 2 * v)
    (Fintype.card_ne_zero (α := P)) hm
  rw [hvar]
  simpa [naiveVar] using hlt

/-- **Plate means are uncorrelated replicates.** In a balanced design with at least one plate,
`n ≥ 1` cells per plate (`n` the number of elements of `S`) and a common cell variance `s2`, the
means of the different plates are uncorrelated, and each has variance `c² v + (s2 - c² v) / n`. -/
theorem covariance_pseudobulk [DecidableEq P] [Nonempty P] [Fintype S] [Nonempty S]
    (h : IsPlateEffectModel m μ Prod.fst δ θ Y c v) {s2 : ℝ} (hs2 : ∀ i, Var[Y i; μ] = s2)
    (d d' : P) :
    cov[pseudobulk Y d, pseudobulk Y d'; μ]
      = if d = d' then c ^ 2 * v + (s2 - c ^ 2 * v) / Fintype.card S else 0 := by
  classical
  exact MathlibExt.Biology.Omics.Pseudobulk.covariance_pseudobulk (h.isRandomIntercept hs2) d d'

end RandomIntercept

end IsPlateEffectModel

/-- **One factor for two values.** For fixed reals with `d₁ ≠ 0`, `t ≠ 0`, `μ₁ ≠ 0` and `μ₂ ≠ 0`,
there is a single `s` with `s (d₁ t μ₁) = t μ₁` and `s (d₂ t μ₂) = t μ₂` if and only if `d₁ = d₂`.
Read with `d_i` the plate effects of two genes on the plate of a cell of bias `t` and `μ_i` their
means, one scaling factor maps both conditional means `d_i t μ_i` to `t μ_i` only when the two
plate effects agree. It is an algebraic statement about these values. -/
theorem exists_cellScale_iff {d₁ d₂ t μ₁ μ₂ : ℝ} (hd₁ : d₁ ≠ 0) (ht : t ≠ 0) (hμ₁ : μ₁ ≠ 0)
    (hμ₂ : μ₂ ≠ 0) :
    (∃ s : ℝ, s * (d₁ * t * μ₁) = t * μ₁ ∧ s * (d₂ * t * μ₂) = t * μ₂) ↔ d₁ = d₂ := by
  constructor
  · rintro ⟨s, h1, h2⟩
    have e1 : s * d₁ = 1 := by
      have : (s * d₁ - 1) * (t * μ₁) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h (mul_ne_zero ht hμ₁)
    have e2 : s * d₂ = 1 := by
      have : (s * d₂ - 1) * (t * μ₂) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h (mul_ne_zero ht hμ₂)
    have hs : s ≠ 0 := by rintro rfl; simp at e1
    exact mul_left_cancel₀ hs (e1.trans e2.symm)
  · rintro rfl
    exact ⟨d₁⁻¹, by field_simp, by field_simp⟩

/-- The expression `1 / (n a) + φ / n`, the conditional squared coefficient of variation of
`condCV2_sum_count_of_negBinomial`, tends to `0` as `n → ∞` (for every real `a`; with the
convention `x / 0 = 0` the first term vanishes when `a = 0`). This is a limit of the closed-form
expression, not a statement about a sequence of models whose plates grow. -/
theorem tendsto_condCV2 (a φ : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / (n * a) + φ / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have := (h1.mul_const a⁻¹).add (h1.const_mul φ)
  simp only [zero_mul, mul_zero, add_zero] at this
  refine this.congr fun n ↦ ?_
  rw [one_div, mul_inv, div_eq_mul_inv]

end Domains.Biology.Omics.PlateEffects
