/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Three-stage gamma–Poisson model and pseudobulk aggregation

For one cell type, one gene and one subject, the three-stage model of Thurman, Ratcliff, Chimenti
and Pezzulo generates the counts of `C` cells with size factors `s_c > 0`. Gamma laws are written
`Gamma(shape, scale)`; Mathlib's `gammaMeasure` takes the shape and the rate, the inverse of the
scale. With dispersions `α > 0` and `σ > 0`:

1. subject level: `θ ~ Gamma(α⁻¹, q * α)` with `q = exp (∑ r, x r * β r)`;
2. cell level: given `θ`, the cell-level expressions `λ_c` are independent `Gamma(σ⁻², θ * σ²)`;
3. technical level: given `(θ, λ)`, the counts `K_c` are independent `Poisson(s_c * λ_c)`.

The pseudobulk count is `∑ c, K_c`, with total size factor `∑ c, s_c` and mean
`μ = (∑ c, s_c) * q`.

## Main definitions

* `subjectLaw α q`: the gamma law with shape `α⁻¹` and scale `q * α`.
* `cellKernel σ C`: the kernel sending `θ` to the law of `θ • G`, where the coordinates of `G` are
  independent gamma variables with shape `σ⁻²` and scale `σ²`.
* `countKernel s`: the kernel sending `λ` to the law of independent Poisson counts with means
  `s_c * λ_c`.
* `threeStageLaw α q σ s`: the joint law `(subjectLaw α q ⊗ₘ cellKernel σ C) ⊗ₘ countKernel s` of
  `((θ, λ), K)`, the last kernel reading only `λ`.

A random triple `((θ, λ), K)` follows the model when its joint law is `threeStageLaw α q σ s`:
`θ` has law `subjectLaw α q`, the conditional law of `λ` given `θ` is `cellKernel σ C θ`, and the
conditional law of `K` given `(θ, λ)` is `countKernel s λ`. For `θ > 0` the cell-level kernel is
the product of the laws `Gamma(σ⁻², θ * σ²)` (`cellKernel_apply_of_pos`), and `θ > 0` almost
surely. Every moment below is derived from this law.

## Main result

`threeStageLaw_pseudobulk`:

* `E θ = q`, `Var θ = α * q²`, and given `θ = t > 0` each `λ_c` has mean `t` and variance
  `σ² * t²`;
* `E (∑ c, K_c) = μ` and
  `Var (∑ c, K_c) = μ + (α + σ² * (1 + α) * (∑ c, s_c²) / (∑ c, s_c)²) * μ²`;
* many cells: along a sequence of designs with `C` cells and size factors `s C`, for each `C`,
  such that `C⁻¹ * ∑ c, s C c → k₁ > 0` and `C⁻¹ * ∑ c, (s C c)² → k₂`, the ratio
  `(∑ c, s_c²) / (∑ c, s_c)²` is `O(1 / C)`, `C` times it tends to `k₂ / k₁²`, and
  `(Var (∑ c, K_c) - μ) / μ² - α → 0`;
* vanishing cell-level variance: as `σ → 0⁺`, with the other parameters fixed, the pseudobulk count
  converges in distribution to the negative binomial law with size `α⁻¹` and mean `μ`, whose
  variance is `μ + α * μ²` (the bulk RNA-seq model of DESeq2).

## Implementation notes

* "As `C_j → ∞`" is read as a sequence of designs indexed by the number of cells `C`, with size
  factors `s C : Fin C → ℝ` and one realization of the model for each `C`.
* "In the limit `σ² → 0`" is read as `σ → 0⁺` with a realization of the model for each `σ > 0`:
  `Gamma(σ⁻², ·)` is undefined at `σ = 0`, so the limit is a limit, stated as convergence in
  distribution (`E f(∑ c, K_c) → ∫ f dNB` for every bounded continuous `f : ℕ → ℝ`, as in
  `MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto`). The proof bounds
  `|E f(∑ c, K_c) - ∫ f dNB| ≤ 2 * ‖f‖ * μ * σ` (`abs_integral_threeStageLaw_sub_le`), coupling
  `Poisson(x + z)` as `Poisson(x) ∗ Poisson(z)`.
* `cellKernel` is defined for every real `θ`, as the law of `θ • G`, so that it is a Markov kernel;
  `countKernel` reads a negative mean as `0`, as `poissonMeasure` takes a mean in `ℝ≥0`. Neither
  convention matters, as `θ > 0` and `λ ≥ 0` almost surely.
* Reused: `ProbabilityTheory.piPoissonKernel` and `ProbabilityTheory.map_sum_pi_poissonMeasure`
  (`MathlibExt.Probability.Distributions.PoissonKernel`), the Greenwood–Yule identity
  `ProbabilityTheory.poissonMixtureReal_gammaMeasure` and `ProbabilityTheory.negBinomialMeasure`,
  the gamma moments and `ProbabilityTheory.gammaMeasure_map_const_mul`
  (`MathlibExt.Probability.Distributions.GammaMoments`), and Mathlib's
  `ProbabilityTheory.poissonMeasure_conv_poissonMeasure`, `ProbabilityTheory.HasLaw` and
  `MeasureTheory.Measure.compProd`.

## References

* A. L. Thurman, J. A. Ratcliff, M. S. Chimenti and A. A. Pezzulo, *Differential gene expression
  analysis for multi-subject single-cell RNA-sequencing studies with aggregateBioVar*,
  Bioinformatics 37 (2021), 3243–3251, Section 2.1 (the three-stage model) and Section 2.2
  (Theorem 1 and its proof).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat BoundedContinuousFunction

namespace Domains.Biology.Omics.PseudobulkGammaPoisson

/-- **Subject-level law of the three-stage gamma–Poisson model.** For subject-level dispersion
`α` and expression level `q`, the gamma law with shape `α⁻¹` and scale `q * α`: Mathlib's
`gammaMeasure` with shape `α⁻¹` and rate `(q * α)⁻¹`. -/
def subjectLaw (α q : ℝ) : Measure ℝ :=
  gammaMeasure α⁻¹ (q * α)⁻¹

-- The law of `C` independent mean-one gamma factors with shape `σ⁻²` and rate `σ⁻²`.
def cellFactorLaw (σ : ℝ) (C : ℕ) : Measure (Fin C → ℝ) :=
  Measure.pi fun _ => gammaMeasure (σ ^ 2)⁻¹ (σ ^ 2)⁻¹

/-- **Cell-level kernel of the three-stage gamma–Poisson model.** For cell-level dispersion `σ`
and `C` cells, the kernel that sends a subject-level expression `θ` to the law of `θ • G`, where
the coordinates `G_c` of `G` are independent gamma variables with shape `σ⁻²` and rate `σ⁻²`
(scale `σ²`). -/
def cellKernel (σ : ℝ) (C : ℕ) : Kernel ℝ (Fin C → ℝ) :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const ℝ (cellFactorLaw σ C)).map
    fun p => p.1 • p.2

/-- **Count kernel of the three-stage gamma–Poisson model.** For cell size factors `s`, the
kernel that sends cell-level expressions `λ` to the law of independent Poisson counts `K_c` with
means `s_c * λ_c`, a negative mean being read as `0`. -/
def countKernel {C : ℕ} (s : Fin C → ℝ) : Kernel (Fin C → ℝ) (Fin C → ℕ) :=
  (piPoissonKernel (Fin C)).comap (fun l c => (s c * l c).toNNReal) (by fun_prop)

/-- **Joint law of the three-stage gamma–Poisson model.** For subject-level dispersion `α`,
expression level `q`, cell-level dispersion `σ` and size factors `s` of `C` cells, the measure
`(subjectLaw α q ⊗ₘ cellKernel σ C) ⊗ₘ countKernel s` on triples `((θ, λ), K)`, the last kernel
reading only `λ`: `θ` is drawn from `subjectLaw α q`, then the cell-level expressions `λ` from
`cellKernel σ C θ`, then the counts `K` from `countKernel s λ`. -/
def threeStageLaw (α q σ : ℝ) {C : ℕ} (s : Fin C → ℝ) :
    Measure ((ℝ × (Fin C → ℝ)) × (Fin C → ℕ)) :=
  (subjectLaw α q ⊗ₘ cellKernel σ C) ⊗ₘ Kernel.prodMkLeft ℝ (countKernel s)

/-! ### The three kernels -/

variable {C : ℕ}

lemma isProbabilityMeasure_subjectLaw {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    IsProbabilityMeasure (subjectLaw α q) :=
  isProbabilityMeasure_gammaMeasure (inv_pos.2 hα) (inv_pos.2 (mul_pos hq hα))

lemma isProbabilityMeasure_cellFactorLaw {σ : ℝ} (hσ : σ ≠ 0) :
    IsProbabilityMeasure (cellFactorLaw σ C) := by
  have h : 0 < (σ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have := isProbabilityMeasure_gammaMeasure h h
  unfold cellFactorLaw
  infer_instance

lemma isMarkovKernel_cellKernel {σ : ℝ} (hσ : σ ≠ 0) : IsMarkovKernel (cellKernel σ C) := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  unfold cellKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

instance (s : Fin C → ℝ) : IsMarkovKernel (countKernel s) := by
  unfold countKernel
  infer_instance

-- The cell-level kernel at `θ` is the law of `θ • G` for `G ~ cellFactorLaw σ C`.
lemma cellKernel_apply {σ : ℝ} (hσ : σ ≠ 0) (θ : ℝ) :
    cellKernel σ C θ = (cellFactorLaw σ C).map (θ • ·) := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  rw [cellKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

-- For `θ > 0`, the cell-level kernel at `θ` is the product of the gamma laws with shape `σ⁻²`
-- and scale `θ * σ²` (rate `(θ * σ²)⁻¹`), the cell-level law of the source.
lemma cellKernel_apply_of_pos {σ θ : ℝ} (hσ : σ ≠ 0) (hθ : 0 < θ) :
    cellKernel σ C θ = Measure.pi fun _ : Fin C => gammaMeasure (σ ^ 2)⁻¹ (θ * σ ^ 2)⁻¹ := by
  have h : 0 < (σ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  rw [cellKernel_apply hσ, cellFactorLaw]
  have hmap : (fun x : Fin C → ℝ => θ • x) = fun x i => (fun y : ℝ => θ * y) (x i) := by
    funext x i
    simp [smul_eq_mul]
  have : ∀ _ : Fin C, SigmaFinite ((gammaMeasure (σ ^ 2)⁻¹ (σ ^ 2)⁻¹).map fun y : ℝ => θ * y) :=
    fun _ => by
      rw [gammaMeasure_map_const_mul h h hθ]
      have := isProbabilityMeasure_gammaMeasure h (div_pos h hθ)
      infer_instance
  rw [hmap, Measure.pi_map_pi (hμ := this) (fun _ => by fun_prop)]
  congr 1
  funext _
  rw [gammaMeasure_map_const_mul h h hθ, mul_inv, div_eq_mul_inv, mul_comm]

-- Summing the counts: given `λ`, the pseudobulk count is Poisson with mean `∑ c, s_c * λ_c`
-- (each mean read as `0` when negative).
lemma countKernel_map_sum (s : Fin C → ℝ) (l : Fin C → ℝ) :
    (countKernel s l).map (fun k => ∑ c, k c) = poissonMeasure (∑ c, (s c * l c).toNNReal) := by
  rw [countKernel, Kernel.comap_apply, piPoissonKernel_apply, map_sum_pi_poissonMeasure]

/-! ### Poisson facts -/

-- The Poisson mean and second moment as lower Lebesgue integrals.
private lemma lintegral_ofReal_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n, ENNReal.ofReal n ∂poissonMeasure r = ENNReal.ofReal r := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_natCast_poissonMeasure r)
    (ae_of_all _ fun n => Nat.cast_nonneg n), integral_natCast_poissonMeasure]

private lemma lintegral_ofReal_sq_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n, ENNReal.ofReal ((n : ℝ) ^ 2) ∂poissonMeasure r = ENNReal.ofReal (r + r ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_natCast_sq_poissonMeasure r)
    (ae_of_all _ fun n => by positivity), integral_natCast_sq_poissonMeasure]

-- Poisson expectations of a function bounded by `B` are `2 * B`-Lipschitz in the mean: write
-- `Po(x + z)` as `Po(x) ∗ Po(z)`; the extra count is nonzero with probability `1 - e^{-z} ≤ z`.
private lemma abs_integral_poissonMeasure_sub_le {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B)
    {x y : ℝ≥0} (hxy : x ≤ y) :
    |∫ n, f n ∂poissonMeasure y - ∫ n, f n ∂poissonMeasure x| ≤ 2 * B * ((y : ℝ) - x) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = x + z := ⟨y - x, (add_tsub_cancel_of_le hxy).symm⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0)
  have hint : ∀ μ : Measure ℕ, IsFiniteMeasure μ → ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 2 * B) →
      Integrable g μ := fun μ _ g hg =>
    Integrable.of_bound (by fun_prop) _ (ae_of_all _ fun n => (Real.norm_eq_abs _).le.trans (hg n))
  have hfB : ∀ n, |f n| ≤ 2 * B := fun n => (hf n).trans (by linarith)
  -- inner bound
  have hinner : ∀ a : ℕ,
      |∫ b, f (a + b) ∂poissonMeasure z - ∫ _b, f a ∂poissonMeasure z| ≤
        2 * B * (1 - Real.exp (-(z : ℝ))) := by
    intro a
    have hg : ∀ b : ℕ, |f (a + b) - f a| ≤ ({0}ᶜ : Set ℕ).indicator (fun _ => 2 * B) b := by
      intro b
      by_cases hb : b = 0
      · subst hb
        simp
      · rw [Set.indicator_of_mem (by simpa using hb)]
        calc |f (a + b) - f a| ≤ |f (a + b)| + |f a| := abs_sub _ _
          _ ≤ B + B := add_le_add (hf _) (hf _)
          _ = 2 * B := by ring
    rw [← integral_sub (hint _ inferInstance _ fun b => hfB _)
      (hint _ inferInstance _ fun _ => hfB _)]
    calc |∫ b, (f (a + b) - f a) ∂poissonMeasure z|
        ≤ ∫ b, |f (a + b) - f a| ∂poissonMeasure z := abs_integral_le_integral_abs
      _ ≤ ∫ b, ({0}ᶜ : Set ℕ).indicator (fun _ => 2 * B) b ∂poissonMeasure z := by
          refine integral_mono ?_ ?_ hg
          · exact (hint _ inferInstance _ fun b => by
              rw [abs_abs]
              calc |f (a + b) - f a| ≤ |f (a + b)| + |f a| := abs_sub _ _
                _ ≤ B + B := add_le_add (hf _) (hf _)
                _ = 2 * B := by ring)
          · exact hint _ inferInstance _ fun b => by
              by_cases hb : b = 0
              · rw [Set.indicator_of_notMem (by simp [hb]), abs_zero]
                positivity
              · rw [Set.indicator_of_mem (by simpa using hb), abs_of_nonneg (by positivity)]
      _ = 2 * B * (1 - Real.exp (-(z : ℝ))) := by
          rw [integral_indicator_const _ (measurableSet_singleton 0).compl, smul_eq_mul,
            measureReal_compl (measurableSet_singleton 0), probReal_univ,
            poissonMeasure_real_singleton]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          ring
  rw [← poissonMeasure_conv_poissonMeasure, integral_conv (hint _ inferInstance _ hfB)]
  have h1 : ∫ n, f n ∂poissonMeasure x = ∫ a, ∫ _b, f a ∂poissonMeasure z ∂poissonMeasure x := by
    simp
  rw [h1, ← integral_sub]
  · calc |∫ a, (∫ b, f (a + b) ∂poissonMeasure z - ∫ _b, f a ∂poissonMeasure z) ∂poissonMeasure x|
        ≤ ∫ a, |∫ b, f (a + b) ∂poissonMeasure z - ∫ _b, f a ∂poissonMeasure z|
            ∂poissonMeasure x := abs_integral_le_integral_abs
      _ ≤ ∫ _a, 2 * B * (1 - Real.exp (-(z : ℝ))) ∂poissonMeasure x := by
          refine integral_mono ?_ (integrable_const _) hinner
          exact hint _ inferInstance _ fun a => by
            rw [abs_abs]
            have := hinner a
            have h2 : 2 * B * (1 - Real.exp (-(z : ℝ))) ≤ 2 * B :=
              mul_le_of_le_one_right (by positivity)
                (by linarith [Real.exp_pos (-(z : ℝ))])
            linarith
      _ = 2 * B * (1 - Real.exp (-(z : ℝ))) := by simp
      _ ≤ 2 * B * (((x + z : ℝ≥0) : ℝ) - x) := by
          push_cast
          have := Real.one_sub_le_exp_neg (z : ℝ)
          have h3 : (1 - Real.exp (-(z : ℝ))) ≤ ((x : ℝ) + z - x) := by linarith
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · exact hint _ inferInstance _ fun a => by
      calc |∫ b, f (a + b) ∂poissonMeasure z| ≤ ∫ b, |f (a + b)| ∂poissonMeasure z :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _b, B ∂poissonMeasure z :=
            integral_mono (hint _ inferInstance _ fun b => by rw [abs_abs]; exact hfB _)
              (integrable_const _) fun b => hf _
        _ = B := by simp
        _ ≤ 2 * B := by linarith
  · exact hint _ inferInstance _ fun a => by simpa using hfB a

/-! ### Moments of the mean-one cell factors -/

section CellFactor

variable {σ : ℝ}

private lemma shape_pos (hσ : σ ≠ 0) : 0 < (σ ^ 2)⁻¹ := inv_pos.2 (by positivity)

private lemma hasLaw_eval_cellFactorLaw (hσ : σ ≠ 0) (c : Fin C) :
    HasLaw (fun g : Fin C → ℝ => g c) (gammaMeasure (σ ^ 2)⁻¹ (σ ^ 2)⁻¹) (cellFactorLaw σ C) := by
  have h := shape_pos hσ
  have := isProbabilityMeasure_gammaMeasure h h
  exact (measurePreserving_eval (fun _ : Fin C => gammaMeasure (σ ^ 2)⁻¹ (σ ^ 2)⁻¹) c).hasLaw

lemma ae_nonneg_cellFactorLaw (hσ : σ ≠ 0) : ∀ᵐ g ∂cellFactorLaw σ C, ∀ c, 0 ≤ g c := by
  rw [ae_all_iff]
  intro c
  exact (hasLaw_eval_cellFactorLaw hσ c).ae_iff (p := fun x : ℝ => 0 ≤ x) (by fun_prop)
    |>.2 (ae_nonneg_gammaMeasure _ _)

lemma memLp_eval_cellFactorLaw (hσ : σ ≠ 0) (c : Fin C) :
    MemLp (fun g : Fin C → ℝ => g c) 2 (cellFactorLaw σ C) :=
  (hasLaw_eval_cellFactorLaw hσ c).memLp (memLp_id_gammaMeasure (shape_pos hσ) (shape_pos hσ))

lemma integral_eval_cellFactorLaw (hσ : σ ≠ 0) (c : Fin C) :
    ∫ g, g c ∂cellFactorLaw σ C = 1 := by
  have h := shape_pos hσ
  rw [(hasLaw_eval_cellFactorLaw hσ c).integral_eq, integral_id_gammaMeasure h h, div_self h.ne']

lemma variance_eval_cellFactorLaw (hσ : σ ≠ 0) (c : Fin C) :
    Var[fun g : Fin C → ℝ => g c; cellFactorLaw σ C] = σ ^ 2 := by
  have h := shape_pos hσ
  rw [(hasLaw_eval_cellFactorLaw hσ c).variance_eq, variance_id_gammaMeasure h h]
  field_simp

-- The weighted sum `∑ c, s_c G_c` has mean `∑ c, s_c` and second moment
-- `(∑ c, s_c)² + σ² * ∑ c, s_c²`.
lemma integral_sum_cellFactorLaw (hσ : σ ≠ 0) (s : Fin C → ℝ) :
    ∫ g, ∑ c, s c * g c ∂cellFactorLaw σ C = ∑ c, s c := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  rw [integral_finsetSum _ fun c _ =>
    ((memLp_eval_cellFactorLaw hσ c).integrable one_le_two).const_mul (s c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_eval_cellFactorLaw hσ c, mul_one]

lemma memLp_sum_cellFactorLaw (hσ : σ ≠ 0) (s : Fin C → ℝ) :
    MemLp (fun g : Fin C → ℝ => ∑ c, s c * g c) 2 (cellFactorLaw σ C) :=
  memLp_finsetSum _ fun c _ => (memLp_eval_cellFactorLaw hσ c).const_mul (s c)

lemma variance_sum_cellFactorLaw (hσ : σ ≠ 0) (s : Fin C → ℝ) :
    Var[fun g : Fin C → ℝ => ∑ c, s c * g c; cellFactorLaw σ C] = σ ^ 2 * ∑ c, s c ^ 2 := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  have h := shape_pos hσ
  have := isProbabilityMeasure_gammaMeasure h h
  have hind : iIndepFun (fun c (g : Fin C → ℝ) => s c * g c) (cellFactorLaw σ C) := by
    have h0 := iIndepFun_pi (μ := fun _ : Fin C => gammaMeasure (σ ^ 2)⁻¹ (σ ^ 2)⁻¹)
      (X := fun c (x : ℝ) => s c * x) (fun _ => by fun_prop)
    exact h0
  have hsum : (fun g : Fin C → ℝ => ∑ c, s c * g c) =
      ∑ c, fun g : Fin C → ℝ => s c * g c := by
    funext g
    simp
  rw [hsum, IndepFun.variance_sum (fun c _ => (memLp_eval_cellFactorLaw hσ c).const_mul (s c))
    fun i _ j _ hij => hind.indepFun hij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [variance_const_mul, variance_eval_cellFactorLaw hσ c]
  ring

lemma integral_sum_sq_cellFactorLaw (hσ : σ ≠ 0) (s : Fin C → ℝ) :
    ∫ g, (∑ c, s c * g c) ^ 2 ∂cellFactorLaw σ C = (∑ c, s c) ^ 2 + σ ^ 2 * ∑ c, s c ^ 2 := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  have h := variance_eq_sub (memLp_sum_cellFactorLaw hσ s)
  rw [variance_sum_cellFactorLaw hσ s] at h
  simp only [Pi.pow_apply] at h
  rw [integral_sum_cellFactorLaw hσ s] at h
  linarith

-- `E |G_c - 1| ≤ |σ|`, from `|x| ≤ (x² + σ²) / (2 |σ|)` and `E (G_c - 1)² = σ²`.
lemma integral_abs_sub_one_cellFactorLaw_le (hσ : σ ≠ 0) (c : Fin C) :
    ∫ g, |g c - 1| ∂cellFactorLaw σ C ≤ |σ| := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  have hσ' : 0 < |σ| := abs_pos.2 hσ
  have hm := memLp_eval_cellFactorLaw hσ c
  have hi : Integrable (fun g : Fin C → ℝ => g c) (cellFactorLaw σ C) := hm.integrable one_le_two
  have hsq : Integrable (fun g : Fin C → ℝ => (g c - 1) ^ 2) (cellFactorLaw σ C) :=
    (hm.sub (memLp_const 1)).integrable_sq
  have hvar : ∫ g, (g c - 1) ^ 2 ∂cellFactorLaw σ C = σ ^ 2 := by
    have h := variance_eval_cellFactorLaw hσ c
    rw [variance_eq_integral hm.aemeasurable, integral_eval_cellFactorLaw hσ c] at h
    exact h
  have hbound : ∀ g : Fin C → ℝ, |g c - 1| ≤ ((g c - 1) ^ 2 + σ ^ 2) / (2 * |σ|) := by
    intro g
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|g c - 1| - |σ|), sq_abs (g c - 1), sq_abs σ]
  calc ∫ g, |g c - 1| ∂cellFactorLaw σ C
      ≤ ∫ g, ((g c - 1) ^ 2 + σ ^ 2) / (2 * |σ|) ∂cellFactorLaw σ C :=
        integral_mono (hi.sub (integrable_const 1)).abs
          ((hsq.add (integrable_const _)).div_const _) hbound
    _ = |σ| := by
        rw [integral_div, integral_add hsq (integrable_const _), hvar]
        simp only [integral_const, probReal_univ, one_smul]
        rw [← sq_abs σ]
        field_simp
        ring

end CellFactor

/-! ### Moments of the subject level -/

section Subject

variable {α q : ℝ}

lemma integrable_id_subjectLaw (hα : 0 < α) (hq : 0 < q) : Integrable id (subjectLaw α q) :=
  integrable_id_gammaMeasure (inv_pos.2 hα) (inv_pos.2 (mul_pos hq hα))

lemma integrable_sq_subjectLaw (hα : 0 < α) (hq : 0 < q) :
    Integrable (fun θ : ℝ => θ ^ 2) (subjectLaw α q) :=
  integrable_sq_gammaMeasure (inv_pos.2 hα) (inv_pos.2 (mul_pos hq hα))

lemma integral_id_subjectLaw (hα : 0 < α) (hq : 0 < q) : ∫ θ, θ ∂subjectLaw α q = q := by
  rw [subjectLaw, integral_id_gammaMeasure (inv_pos.2 hα) (inv_pos.2 (mul_pos hq hα))]
  field_simp

lemma integral_sq_subjectLaw (hα : 0 < α) (hq : 0 < q) :
    ∫ θ, θ ^ 2 ∂subjectLaw α q = q ^ 2 * (1 + α) := by
  rw [subjectLaw, integral_sq_gammaMeasure (inv_pos.2 hα) (inv_pos.2 (mul_pos hq hα))]
  field_simp

end Subject

/-! ### Iterated integrals over the joint law -/

section Joint

variable {α q σ : ℝ}

private lemma sum_toNNReal_eq {s : Fin C → ℝ} (hs : ∀ c, 0 ≤ s c) {θ : ℝ} (hθ : 0 ≤ θ)
    {g : Fin C → ℝ} (hg : ∀ c, 0 ≤ g c) :
    ((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) = θ * ∑ c, s c * g c := by
  rw [NNReal.coe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (hs c) (mul_nonneg hθ (hg c)))]
  ring

-- Integrating a function of the pseudobulk count `∑ c, K_c` against the joint law: first the
-- Poisson count given `(θ, λ)`, then `λ = θ • G` given `θ`, then `θ`.
lemma lintegral_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) (s : Fin C → ℝ)
    (F : ℕ → ℝ≥0∞) :
    ∫⁻ x, F (∑ c, x.2 c) ∂threeStageLaw α q σ s =
      ∫⁻ θ, ∫⁻ g, ∫⁻ n, F n ∂poissonMeasure (∑ c, (s c * (θ * g c)).toNNReal) ∂cellFactorLaw σ C
        ∂subjectLaw α q := by
  have := isMarkovKernel_cellKernel (C := C) hσ
  have := isProbabilityMeasure_subjectLaw hα hq
  have hF : Measurable F := measurable_of_countable F
  rw [threeStageLaw, Measure.lintegral_compProd
    (f := fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => F (∑ c, x.2 c))
    (hF.comp (by fun_prop))]
  have inner : ∀ y : ℝ × (Fin C → ℝ), ∫⁻ k, F (∑ c, k c) ∂Kernel.prodMkLeft ℝ (countKernel s) y =
      ∫⁻ n, F n ∂poissonMeasure (∑ c, (s c * y.2 c).toNNReal) := by
    intro y
    rw [Kernel.prodMkLeft_apply, ← countKernel_map_sum, lintegral_map hF (by fun_prop)]
  simp_rw [inner]
  have hm : Measurable fun l : Fin C → ℝ =>
      ∫⁻ n, F n ∂poissonMeasure (∑ c, (s c * l c).toNNReal) :=
    (Measure.measurable_lintegral hF).comp (measurable_poissonMeasure.comp (by fun_prop))
  rw [Measure.lintegral_compProd
    (f := fun a : ℝ × (Fin C → ℝ) => ∫⁻ n, F n ∂poissonMeasure (∑ c, (s c * a.2 c).toNNReal))
    (hm.comp measurable_snd)]
  refine lintegral_congr fun θ => ?_
  rw [cellKernel_apply hσ, lintegral_map hm (by fun_prop)]
  rfl

lemma isProbabilityMeasure_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0)
    (s : Fin C → ℝ) : IsProbabilityMeasure (threeStageLaw α q σ s) := by
  have := isMarkovKernel_cellKernel (C := C) hσ
  have := isProbabilityMeasure_subjectLaw hα hq
  unfold threeStageLaw
  infer_instance

private lemma ae_nonneg_subjectLaw (α q : ℝ) : ∀ᵐ θ ∂subjectLaw α q, 0 ≤ θ :=
  ae_nonneg_gammaMeasure _ _

-- `E[∑ c, K_c] = (∑ c, s_c) * q` under the joint law, as a lower integral.
lemma lintegral_count_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) {s : Fin C → ℝ}
    (hs : ∀ c, 0 ≤ s c) :
    ∫⁻ x, ENNReal.ofReal ((∑ c, x.2 c : ℕ) : ℝ) ∂threeStageLaw α q σ s =
      ENNReal.ofReal ((∑ c, s c) * q) := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  have := isProbabilityMeasure_subjectLaw hα hq
  rw [lintegral_threeStageLaw hα hq hσ s fun n => ENNReal.ofReal n]
  simp_rw [lintegral_ofReal_poissonMeasure]
  have hint := (memLp_sum_cellFactorLaw hσ s).integrable one_le_two
  have step : ∀ᵐ θ ∂subjectLaw α q,
      ∫⁻ g, ENNReal.ofReal ((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) ∂cellFactorLaw σ C =
        ENNReal.ofReal (θ * ∑ c, s c) := by
    filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
    have h1 : ∀ᵐ g ∂cellFactorLaw σ C,
        ENNReal.ofReal ((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) =
          ENNReal.ofReal (θ * ∑ c, s c * g c) := by
      filter_upwards [ae_nonneg_cellFactorLaw hσ] with g hg
      rw [sum_toNNReal_eq hs hθ hg]
    rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul θ)]
    · rw [integral_const_mul, integral_sum_cellFactorLaw hσ s]
    · filter_upwards [ae_nonneg_cellFactorLaw hσ] with g hg
      exact mul_nonneg hθ (Finset.sum_nonneg fun c _ => mul_nonneg (hs c) (hg c))
  rw [lintegral_congr_ae step, ← ofReal_integral_eq_lintegral_ofReal
    (f := fun θ => θ * ∑ c, s c) ((integrable_id_subjectLaw hα hq).mul_const _)]
  · rw [integral_mul_const, integral_id_subjectLaw hα hq, mul_comm]
  · filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
    exact mul_nonneg hθ (Finset.sum_nonneg fun c _ => hs c)

-- `E[(∑ c, K_c)²]` under the joint law, as a lower integral.
lemma lintegral_count_sq_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) {s : Fin C → ℝ}
    (hs : ∀ c, 0 ≤ s c) :
    ∫⁻ x, ENNReal.ofReal (((∑ c, x.2 c : ℕ) : ℝ) ^ 2) ∂threeStageLaw α q σ s =
      ENNReal.ofReal ((∑ c, s c) * q +
        q ^ 2 * (1 + α) * ((∑ c, s c) ^ 2 + σ ^ 2 * ∑ c, s c ^ 2)) := by
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  have := isProbabilityMeasure_subjectLaw hα hq
  rw [lintegral_threeStageLaw hα hq hσ s fun n => ENNReal.ofReal ((n : ℝ) ^ 2)]
  simp_rw [lintegral_ofReal_sq_poissonMeasure]
  have hm := memLp_sum_cellFactorLaw hσ s
  have hint := hm.integrable one_le_two
  have hsq := hm.integrable_sq
  set B := (∑ c, s c) ^ 2 + σ ^ 2 * ∑ c, s c ^ 2 with hB
  have step : ∀ᵐ θ ∂subjectLaw α q,
      ∫⁻ g, ENNReal.ofReal (((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) +
          ((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) ^ 2) ∂cellFactorLaw σ C =
        ENNReal.ofReal (θ * ∑ c, s c + θ ^ 2 * B) := by
    filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
    have h1 : ∀ᵐ g ∂cellFactorLaw σ C,
        ENNReal.ofReal (((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) +
          ((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) ^ 2) =
          ENNReal.ofReal (θ * ∑ c, s c * g c + θ ^ 2 * (∑ c, s c * g c) ^ 2) := by
      filter_upwards [ae_nonneg_cellFactorLaw hσ] with g hg
      rw [sum_toNNReal_eq hs hθ hg]
      ring_nf
    rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal
      (f := fun g : Fin C → ℝ => θ * ∑ c, s c * g c + θ ^ 2 * (∑ c, s c * g c) ^ 2)
      ((hint.const_mul θ).add (hsq.const_mul (θ ^ 2)))]
    · rw [integral_add (hint.const_mul θ) (hsq.const_mul (θ ^ 2)), integral_const_mul,
        integral_const_mul, integral_sum_cellFactorLaw hσ s, integral_sum_sq_cellFactorLaw hσ s]
    · filter_upwards [ae_nonneg_cellFactorLaw hσ] with g hg
      have : 0 ≤ ∑ c, s c * g c := Finset.sum_nonneg fun c _ => mul_nonneg (hs c) (hg c)
      positivity
  have hθ1 : Integrable (fun θ : ℝ => θ) (subjectLaw α q) := integrable_id_subjectLaw hα hq
  have hθ2 := integrable_sq_subjectLaw hα hq
  rw [lintegral_congr_ae step, ← ofReal_integral_eq_lintegral_ofReal
    (f := fun θ => θ * ∑ c, s c + θ ^ 2 * B) ((hθ1.mul_const _).add (hθ2.mul_const _))]
  · rw [integral_add (hθ1.mul_const _) (hθ2.mul_const _), integral_mul_const,
      integral_mul_const, integral_id_subjectLaw hα hq, integral_sq_subjectLaw hα hq]
    ring_nf
  · filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
    have : 0 ≤ ∑ c, s c := Finset.sum_nonneg fun c _ => hs c
    have : 0 ≤ B := by positivity
    positivity

-- Mean, second moment and square integrability of the pseudobulk count under the joint law.
lemma integral_count_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) {s : Fin C → ℝ}
    (hs : ∀ c, 0 ≤ s c) :
    ∫ x, ((∑ c, x.2 c : ℕ) : ℝ) ∂threeStageLaw α q σ s = (∑ c, s c) * q := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Nat.cast_nonneg _)
    (Measurable.aestronglyMeasurable (by fun_prop)), lintegral_count_threeStageLaw hα hq hσ hs,
    ENNReal.toReal_ofReal (mul_nonneg (Finset.sum_nonneg fun c _ => hs c) hq.le)]

lemma integral_count_sq_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) {s : Fin C → ℝ}
    (hs : ∀ c, 0 ≤ s c) :
    ∫ x, ((∑ c, x.2 c : ℕ) : ℝ) ^ 2 ∂threeStageLaw α q σ s =
      (∑ c, s c) * q + q ^ 2 * (1 + α) * ((∑ c, s c) ^ 2 + σ ^ 2 * ∑ c, s c ^ 2) := by
  have : 0 ≤ ∑ c, s c := Finset.sum_nonneg fun c _ => hs c
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => by positivity)
    (Measurable.aestronglyMeasurable (by fun_prop)), lintegral_count_sq_threeStageLaw hα hq hσ hs,
    ENNReal.toReal_ofReal (by positivity)]

lemma memLp_count_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) {s : Fin C → ℝ}
    (hs : ∀ c, 0 ≤ s c) :
    MemLp (fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => ((∑ c, x.2 c : ℕ) : ℝ)) 2
      (threeStageLaw α q σ s) := by
  refine (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).2
    ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity),
    lintegral_count_sq_threeStageLaw hα hq hσ hs]
  exact ENNReal.ofReal_lt_top

end Joint

/-! ### The parametrization of the first two stages -/

section Parametrization

variable {α q σ : ℝ}

-- `Var θ = α * q²` for `θ` with law `subjectLaw α q`.
lemma variance_id_subjectLaw (hα : 0 < α) (hq : 0 < q) :
    Var[id; subjectLaw α q] = α * q ^ 2 := by
  rw [subjectLaw, variance_id_gammaMeasure (inv_pos.2 hα) (inv_pos.2 (mul_pos hq hα))]
  field_simp

-- Given `θ = t > 0`, each `λ_c` has conditional mean `t` and conditional variance `σ² * t²`.
lemma integral_cellKernel (hσ : σ ≠ 0) {t : ℝ} (ht : 0 < t) (c : Fin C) :
    ∫ v, v c ∂cellKernel σ C t = t := by
  have h : 0 < (σ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have hr : 0 < (t * σ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have := isProbabilityMeasure_gammaMeasure h hr
  rw [cellKernel_apply_of_pos hσ ht,
    integral_comp_eval (μ := fun _ : Fin C => gammaMeasure (σ ^ 2)⁻¹ (t * σ ^ 2)⁻¹)
      (f := fun x : ℝ => x) aestronglyMeasurable_id, integral_id_gammaMeasure h hr]
  field_simp

lemma variance_cellKernel (hσ : σ ≠ 0) {t : ℝ} (ht : 0 < t) (c : Fin C) :
    Var[fun v : Fin C → ℝ => v c; cellKernel σ C t] = σ ^ 2 * t ^ 2 := by
  have h : 0 < (σ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have hr : 0 < (t * σ ^ 2)⁻¹ := inv_pos.2 (by positivity)
  have := isProbabilityMeasure_gammaMeasure h hr
  have hlaw : HasLaw (fun v : Fin C → ℝ => v c) (gammaMeasure (σ ^ 2)⁻¹ (t * σ ^ 2)⁻¹)
      (cellKernel σ C t) := by
    rw [cellKernel_apply_of_pos hσ ht]
    exact (measurePreserving_eval (fun _ : Fin C => gammaMeasure (σ ^ 2)⁻¹ (t * σ ^ 2)⁻¹) c).hasLaw
  rw [hlaw.variance_eq, variance_id_gammaMeasure h hr]
  field_simp

-- Under the joint law, `θ` has law `subjectLaw α q`.
lemma hasLaw_subject_of_hasLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) {s : Fin C → ℝ}
    {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {θ : Ω → ℝ}
    {l : Ω → Fin C → ℝ} {K : Ω → Fin C → ℕ}
    (h : HasLaw (fun ω => ((θ ω, l ω), K ω)) (threeStageLaw α q σ s) P) :
    HasLaw θ (subjectLaw α q) P := by
  have := isMarkovKernel_cellKernel (C := C) hσ
  have := isProbabilityMeasure_subjectLaw hα hq
  have hfst : HasLaw (fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => x.1.1) (subjectLaw α q)
      (threeStageLaw α q σ s) := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp : (fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => x.1.1) = Prod.fst ∘ Prod.fst := rfl
    have h1 : ((subjectLaw α q ⊗ₘ cellKernel σ C) ⊗ₘ Kernel.prodMkLeft ℝ (countKernel s)).map
        Prod.fst = subjectLaw α q ⊗ₘ cellKernel σ C := Measure.fst_compProd _ _
    rw [hcomp, threeStageLaw, ← Measure.map_map measurable_fst measurable_fst, h1]
    exact Measure.fst_compProd _ _
  exact hfst.comp h

end Parametrization

/-! ### Mean and variance of the pseudobulk count -/

section Moments

variable {α q σ : ℝ}

-- Clauses one and two of the theorem: `E K = μ` and the exact variance, for random variables
-- whose joint law is the three-stage law.
lemma mean_variance_of_hasLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) {s : Fin C → ℝ}
    (hs : ∀ c, 0 ≤ s c) {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {θ : Ω → ℝ}
    {l : Ω → Fin C → ℝ} {K : Ω → Fin C → ℕ}
    (h : HasLaw (fun ω => ((θ ω, l ω), K ω)) (threeStageLaw α q σ s) P) :
    P[fun ω => ∑ c, (K ω c : ℝ)] = (∑ c, s c) * q ∧
      Var[fun ω => ∑ c, (K ω c : ℝ); P] = (∑ c, s c) * q +
        (α + σ ^ 2 * (1 + α) * ((∑ c, s c ^ 2) / (∑ c, s c) ^ 2)) * ((∑ c, s c) * q) ^ 2 := by
  have := isProbabilityMeasure_threeStageLaw hα hq hσ s
  set Nf : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) → ℝ := fun x => ((∑ c, x.2 c : ℕ) : ℝ) with hNf
  have hcomp : (fun ω => ∑ c, (K ω c : ℝ)) = Nf ∘ fun ω => ((θ ω, l ω), K ω) := by
    funext ω
    simp [hNf]
  have hNm : Measurable Nf := by
    rw [hNf]
    fun_prop
  have hmean : P[fun ω => ∑ c, (K ω c : ℝ)] = (∑ c, s c) * q := by
    rw [hcomp, h.integral_comp hNm.aestronglyMeasurable, integral_count_threeStageLaw hα hq hσ hs]
  refine ⟨hmean, ?_⟩
  rw [hcomp, ← variance_map (by rw [h.map_eq]; exact hNm.aemeasurable) h.aemeasurable, h.map_eq,
    variance_eq_sub (memLp_count_threeStageLaw hα hq hσ hs)]
  simp only [Pi.pow_apply]
  rw [integral_count_sq_threeStageLaw hα hq hσ hs, integral_count_threeStageLaw hα hq hσ hs]
  set S := ∑ c, s c
  set S₂ := ∑ c, s c ^ 2
  by_cases hS : S = 0
  · have hall : ∀ c ∈ Finset.univ, s c = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hs c).1 hS
    have hS₂ : S₂ = 0 := Finset.sum_eq_zero fun c hc => by simp [hall c hc]
    rw [hS, hS₂]
    ring
  · field_simp
    ring

/-! ### Many cells -/

-- Under the growth conditions, `C * (∑ c, s_c²) / (∑ c, s_c)² → k₂ / k₁²`.
private lemma tendsto_mul_ratio {s : ∀ C : ℕ, Fin C → ℝ} {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (h₁ : Tendsto (fun C : ℕ => (∑ c, s C c) / C) atTop (𝓝 k₁))
    (h₂ : Tendsto (fun C : ℕ => (∑ c, s C c ^ 2) / C) atTop (𝓝 k₂)) :
    Tendsto (fun C : ℕ => C * ((∑ c, s C c ^ 2) / (∑ c, s C c) ^ 2)) atTop
      (𝓝 (k₂ / k₁ ^ 2)) := by
  have h := h₂.div (h₁.pow 2) (pow_ne_zero 2 hk₁.ne')
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with C hC
  have hC' : (C : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [div_pow]
  by_cases hS : ∑ c, s C c = 0
  · simp [hS]
  · field_simp

private lemma tendsto_ratio {s : ∀ C : ℕ, Fin C → ℝ} {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (h₁ : Tendsto (fun C : ℕ => (∑ c, s C c) / C) atTop (𝓝 k₁))
    (h₂ : Tendsto (fun C : ℕ => (∑ c, s C c ^ 2) / C) atTop (𝓝 k₂)) :
    Tendsto (fun C : ℕ => (∑ c, s C c ^ 2) / (∑ c, s C c) ^ 2) atTop (𝓝 0) := by
  have h := (tendsto_mul_ratio hk₁ h₁ h₂).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with C hC
  have hC' : (C : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

private lemma isBigO_ratio {s : ∀ C : ℕ, Fin C → ℝ} {k₁ k₂ : ℝ} (hk₁ : 0 < k₁)
    (h₁ : Tendsto (fun C : ℕ => (∑ c, s C c) / C) atTop (𝓝 k₁))
    (h₂ : Tendsto (fun C : ℕ => (∑ c, s C c ^ 2) / C) atTop (𝓝 k₂)) :
    (fun C : ℕ => (∑ c, s C c ^ 2) / (∑ c, s C c) ^ 2) =O[atTop] fun C : ℕ => (C : ℝ)⁻¹ := by
  have h := ((tendsto_mul_ratio hk₁ h₁ h₂).isBigO_one ℝ).mul
    (Asymptotics.isBigO_refl (fun C : ℕ => (C : ℝ)⁻¹) atTop)
  simp only [one_mul] at h
  refine h.congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop 1] with C hC
  have hC' : (C : ℝ) ≠ 0 := by positivity
  field_simp

end Moments

/-! ### Vanishing cell-level dispersion: the negative binomial limit -/

section Limit

variable {α q σ : ℝ}

private lemma abs_integral_le_of_abs_le {β : Type*} {_ : MeasurableSpace β} {μ : Measure β}
    [IsProbabilityMeasure μ] {f : β → ℝ} {B : ℝ} (h : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (h x))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this

-- The Lipschitz bound for any two means.
private lemma abs_integral_poissonMeasure_sub_le' {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B)
    (x y : ℝ≥0) :
    |∫ n, f n ∂poissonMeasure y - ∫ n, f n ∂poissonMeasure x| ≤ 2 * B * |(y : ℝ) - x| := by
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hxy))]
    exact abs_integral_poissonMeasure_sub_le hf hxy
  · rw [abs_sub_comm, abs_sub_comm (y : ℝ), abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hxy))]
    exact abs_integral_poissonMeasure_sub_le hf hxy

-- The kernel `θ ↦ Po(S * θ)`.
def subjectPoissonKernel (S : ℝ) : Kernel ℝ ℕ :=
  poissonMeasureKernel.comap (fun θ : ℝ => (S * θ).toNNReal) (by fun_prop)

instance (S : ℝ) : IsMarkovKernel (subjectPoissonKernel S) := by
  unfold subjectPoissonKernel
  infer_instance

-- The negative binomial law with size `α⁻¹` and mean `S * q` is the Poisson mixture over `S * θ`,
-- `θ ~ subjectLaw α q` (the two-stage model of DESeq2).
lemma negBinomialMeasure_eq_comp (hα : 0 < α) (hq : 0 < q) {S : ℝ} (hS : 0 ≤ S) :
    negBinomialMeasure α⁻¹ (S * q) = subjectPoissonKernel S ∘ₘ subjectLaw α q := by
  have := isProbabilityMeasure_subjectLaw hα hq
  refine Measure.ext_iff_singleton.2 fun k => ?_
  rw [negBinomialMeasure_singleton, Measure.bind_apply (measurableSet_singleton k)
    (Kernel.aemeasurable _)]
  simp only [subjectPoissonKernel, Kernel.comap_apply, poissonMeasureKernel_apply,
    poissonMeasure_singleton]
  have hae : ∀ᵐ θ ∂subjectLaw α q,
      ENNReal.ofReal (Real.exp (-((S * θ).toNNReal : ℝ)) * ((S * θ).toNNReal : ℝ) ^ k / (k ! : ℝ)) =
        ENNReal.ofReal (Real.exp (-(S * θ)) * (S * θ) ^ k / (k ! : ℝ)) := by
    filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
    rw [Real.coe_toNNReal _ (mul_nonneg hS hθ)]
  have hbound : ∀ᵐ θ ∂subjectLaw α q, ‖Real.exp (-(S * θ)) * (S * θ) ^ k / (k ! : ℝ)‖ ≤ 1 := by
    filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
    have h := poissonMeasure_real_singleton (S * θ).toNNReal k
    rw [Real.coe_toNNReal _ (mul_nonneg hS hθ)] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← h]
    exact measureReal_le_one
  have hint : Integrable (fun θ => Real.exp (-(S * θ)) * (S * θ) ^ k / (k ! : ℝ))
      (subjectLaw α q) :=
    ⟨Measurable.aestronglyMeasurable (by fun_prop), HasFiniteIntegral.of_bounded hbound⟩
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hint
    (by filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
        have := mul_nonneg hS hθ
        positivity)]
  congr 1
  rcases hS.eq_or_lt with rfl | hS
  · rw [zero_mul, negBinomialReal_mean_zero (inv_pos.2 hα)]
    rcases k with _ | k <;> simp
  · have hmap := gammaMeasure_map_const_mul (inv_pos.2 hα) (inv_pos.2 (mul_pos hq hα)) hS
    have h1 : ∫ θ, Real.exp (-(S * θ)) * (S * θ) ^ k / (k ! : ℝ) ∂subjectLaw α q =
        poissonMixtureReal ((subjectLaw α q).map fun θ => S * θ) k := by
      rw [poissonMixtureReal, integral_map (by fun_prop)
        (Continuous.aestronglyMeasurable (by fun_prop))]
    rw [h1, subjectLaw, hmap,
      poissonMixtureReal_gammaMeasure (inv_pos.2 hα) (div_pos (inv_pos.2 (mul_pos hq hα)) hS)]
    congr 1
    field_simp

-- Integrating a bounded function of the pseudobulk count against the joint law.
lemma integral_threeStageLaw (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0) (s : Fin C → ℝ)
    {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B) :
    ∫ x, f (∑ c, x.2 c) ∂threeStageLaw α q σ s =
      ∫ θ, ∫ g, ∫ n, f n ∂poissonMeasure (∑ c, (s c * (θ * g c)).toNNReal) ∂cellFactorLaw σ C
        ∂subjectLaw α q := by
  have := isMarkovKernel_cellKernel (C := C) hσ
  have := isProbabilityMeasure_subjectLaw hα hq
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  have hfm : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  rw [threeStageLaw, Measure.integral_compProd
    (f := fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => f (∑ c, x.2 c))
    (Integrable.of_bound (hfm.comp_measurable (by fun_prop)).aestronglyMeasurable B
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf _)))]
  have inner : ∀ y : ℝ × (Fin C → ℝ), ∫ k, f (∑ c, k c) ∂Kernel.prodMkLeft ℝ (countKernel s) y =
      ∫ n, f n ∂poissonMeasure (∑ c, (s c * y.2 c).toNNReal) := by
    intro y
    rw [Kernel.prodMkLeft_apply, ← countKernel_map_sum,
      integral_map (by fun_prop) hfm.aestronglyMeasurable]
  simp_rw [inner]
  have hsm : StronglyMeasurable fun l : Fin C → ℝ =>
      ∫ n, f n ∂poissonMeasure (∑ c, (s c * l c).toNNReal) :=
    StronglyMeasurable.integral_kernel (κ := poissonMeasureKernel.comap
      (fun l : Fin C → ℝ => ∑ c, (s c * l c).toNNReal) (by fun_prop)) hfm
  rw [Measure.integral_compProd
    (f := fun a : ℝ × (Fin C → ℝ) => ∫ n, f n ∂poissonMeasure (∑ c, (s c * a.2 c).toNNReal))
    (Integrable.of_bound (hsm.comp_measurable measurable_snd).aestronglyMeasurable B
      (ae_of_all _ fun a => (Real.norm_eq_abs _).le.trans (abs_integral_le_of_abs_le hf)))]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only
  rw [cellKernel_apply hσ, integral_map (by fun_prop) hsm.aestronglyMeasurable]
  rfl

-- The negative binomial expectation as an iterated integral over the two-stage model.
lemma integral_negBinomialMeasure_eq (hα : 0 < α) (hq : 0 < q) {S : ℝ} (hS : 0 ≤ S)
    {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B) :
    ∫ n, f n ∂negBinomialMeasure α⁻¹ (S * q) =
      ∫ θ, ∫ n, f n ∂poissonMeasure (S * θ).toNNReal ∂subjectLaw α q := by
  have := isProbabilityMeasure_subjectLaw hα hq
  have hfm : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  rw [negBinomialMeasure_eq_comp hα hq hS, ← Measure.snd_compProd, Measure.snd,
    integral_map measurable_snd.aemeasurable hfm.aestronglyMeasurable,
    Measure.integral_compProd (f := fun x : ℝ × ℕ => f x.2)
      (Integrable.of_bound (hfm.comp_measurable measurable_snd).aestronglyMeasurable B
        (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf _)))]
  rfl

-- The quantitative bound behind the negative binomial limit: for `|f| ≤ B`,
-- `|E f(∑ c, K_c) - E_NB f| ≤ 2 * B * (∑ c, s_c) * q * |σ|`.
lemma abs_integral_threeStageLaw_sub_le (hα : 0 < α) (hq : 0 < q) (hσ : σ ≠ 0)
    {s : Fin C → ℝ} (hs : ∀ c, 0 ≤ s c) {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B) :
    |∫ x, f (∑ c, x.2 c) ∂threeStageLaw α q σ s -
        ∫ n, f n ∂negBinomialMeasure α⁻¹ ((∑ c, s c) * q)| ≤
      2 * B * ((∑ c, s c) * q) * |σ| := by
  set S := ∑ c, s c with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun c _ => hs c
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf 0)
  have := isProbabilityMeasure_subjectLaw hα hq
  have := isProbabilityMeasure_cellFactorLaw (C := C) hσ
  have hfm : StronglyMeasurable f := (measurable_of_countable f).stronglyMeasurable
  rw [integral_threeStageLaw hα hq hσ s hf, integral_negBinomialMeasure_eq hα hq hS hf]
  set h : ℝ≥0 → ℝ := fun r => ∫ n, f n ∂poissonMeasure r with hhdef
  have hh : ∀ r, |h r| ≤ B := fun r => abs_integral_le_of_abs_le hf
  have hhm : StronglyMeasurable h :=
    StronglyMeasurable.integral_kernel (κ := poissonMeasureKernel) hfm
  have hF : StronglyMeasurable fun p : ℝ × (Fin C → ℝ) =>
      h (∑ c, (s c * (p.1 * p.2 c)).toNNReal) :=
    hhm.comp_measurable (by fun_prop)
  have hi1 : Integrable (fun θ => ∫ g, h (∑ c, (s c * (θ * g c)).toNNReal) ∂cellFactorLaw σ C)
      (subjectLaw α q) :=
    Integrable.of_bound (hF.integral_prod_right' (f := fun p : ℝ × (Fin C → ℝ) =>
      h (∑ c, (s c * (p.1 * p.2 c)).toNNReal))).aestronglyMeasurable B
      (ae_of_all _ fun θ => (Real.norm_eq_abs _).le.trans
        (abs_integral_le_of_abs_le fun g => hh _))
  have hi2 : Integrable (fun θ : ℝ => h (S * θ).toNNReal) (subjectLaw α q) :=
    Integrable.of_bound (hhm.comp_measurable (by fun_prop)).aestronglyMeasurable B
      (ae_of_all _ fun θ => (Real.norm_eq_abs _).le.trans (hh _))
  rw [← integral_sub hi1 hi2]
  have hgi : ∀ c, Integrable (fun g : Fin C → ℝ => |g c - 1|) (cellFactorLaw σ C) := fun c =>
    (((memLp_eval_cellFactorLaw hσ c).integrable one_le_two).sub (integrable_const 1)).abs
  have key : ∀ᵐ θ ∂subjectLaw α q,
      |∫ g, h (∑ c, (s c * (θ * g c)).toNNReal) ∂cellFactorLaw σ C - h (S * θ).toNNReal| ≤
        2 * B * S * |σ| * θ := by
    filter_upwards [ae_nonneg_subjectLaw α q] with θ hθ
    have e1 : h (S * θ).toNNReal = ∫ _g, h (S * θ).toNNReal ∂cellFactorLaw σ C := by simp
    have hint1 : Integrable (fun g : Fin C → ℝ => h (∑ c, (s c * (θ * g c)).toNNReal))
        (cellFactorLaw σ C) :=
      Integrable.of_bound (hhm.comp_measurable (by fun_prop)).aestronglyMeasurable B
        (ae_of_all _ fun g => (Real.norm_eq_abs _).le.trans (hh _))
    have hint2 : Integrable (fun g : Fin C → ℝ => 2 * B * θ * ∑ c, s c * |g c - 1|)
        (cellFactorLaw σ C) :=
      (integrable_finsetSum _ fun c _ => (hgi c).const_mul (s c)).const_mul _
    rw [e1, ← integral_sub hint1 (integrable_const _)]
    calc |∫ g, (h (∑ c, (s c * (θ * g c)).toNNReal) - h (S * θ).toNNReal) ∂cellFactorLaw σ C|
        ≤ ∫ g, |h (∑ c, (s c * (θ * g c)).toNNReal) - h (S * θ).toNNReal| ∂cellFactorLaw σ C :=
          abs_integral_le_integral_abs
      _ ≤ ∫ g, 2 * B * θ * ∑ c, s c * |g c - 1| ∂cellFactorLaw σ C := by
          refine integral_mono_ae (hint1.sub (integrable_const _)).abs hint2 ?_
          filter_upwards [ae_nonneg_cellFactorLaw hσ] with g hg
          refine (abs_integral_poissonMeasure_sub_le' hf _ _).trans ?_
          have e2 : ((∑ c, (s c * (θ * g c)).toNNReal : ℝ≥0) : ℝ) - ((S * θ).toNNReal : ℝ) =
              θ * ∑ c, s c * (g c - 1) := by
            rw [sum_toNNReal_eq hs hθ hg, Real.coe_toNNReal _ (mul_nonneg hS hθ), hSdef]
            simp only [mul_sub, Finset.sum_sub_distrib, mul_one]
            ring
          rw [e2, abs_mul, abs_of_nonneg hθ, mul_assoc (2 * B)]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [abs_mul, abs_of_nonneg (hs c)]
      _ = 2 * B * θ * ∑ c, s c * ∫ g, |g c - 1| ∂cellFactorLaw σ C := by
          rw [integral_const_mul, integral_finsetSum _ fun c _ => (hgi c).const_mul (s c)]
          simp_rw [integral_const_mul]
      _ ≤ 2 * B * θ * ∑ c, s c * |σ| := by
          gcongr with c
          · exact hs c
          · exact integral_abs_sub_one_cellFactorLaw_le hσ c
      _ = 2 * B * S * |σ| * θ := by
          rw [← Finset.sum_mul, ← hSdef]
          ring
  have hθi : Integrable (fun θ : ℝ => 2 * B * S * |σ| * θ) (subjectLaw α q) :=
    (integrable_id_subjectLaw hα hq).const_mul _
  calc |∫ θ, (∫ g, h (∑ c, (s c * (θ * g c)).toNNReal) ∂cellFactorLaw σ C -
          h (S * θ).toNNReal) ∂subjectLaw α q|
      ≤ ∫ θ, |∫ g, h (∑ c, (s c * (θ * g c)).toNNReal) ∂cellFactorLaw σ C -
          h (S * θ).toNNReal| ∂subjectLaw α q := abs_integral_le_integral_abs
    _ ≤ ∫ θ, 2 * B * S * |σ| * θ ∂subjectLaw α q := integral_mono_ae (hi1.sub hi2).abs hθi key
    _ = 2 * B * (S * q) * |σ| := by
        rw [integral_const_mul, integral_id_subjectLaw hα hq]
        ring

-- The negative binomial limit for the canonical realization.
lemma tendsto_integral_threeStageLaw (hα : 0 < α) (hq : 0 < q) {s : Fin C → ℝ}
    (hs : ∀ c, 0 ≤ s c) {f : ℕ → ℝ} {B : ℝ} (hf : ∀ n, |f n| ≤ B) :
    Tendsto (fun σ => ∫ x, f (∑ c, x.2 c) ∂threeStageLaw α q σ s) (𝓝[>] 0)
      (𝓝 (∫ n, f n ∂negBinomialMeasure α⁻¹ ((∑ c, s c) * q))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun σ : ℝ => 2 * B * ((∑ c, s c) * q) * |σ|) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun σ : ℝ => 2 * B * ((∑ c, s c) * q) * |σ|) (𝓝 0)
        (𝓝 (2 * B * ((∑ c, s c) * q) * |0|)) :=
      ((continuous_const.mul continuous_abs).tendsto 0)
    rw [abs_zero, mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [Real.norm_eq_abs]
  exact abs_integral_threeStageLaw_sub_le hα hq hσ.ne' hs hf

end Limit

/-! ### The theorem -/

universe u

/-- **Three-stage gamma–Poisson model: pseudobulk mean, variance and limits.** Let `α > 0`, let
`x` and `β` be covariates and coefficients, and let `q = exp (∑ r, x r * β r)`. Random variables
`θ`, `λ = (λ_c)` and `K = (K_c)` follow the model when their joint law is
`threeStageLaw α q σ s`: `θ` is gamma with shape `α⁻¹` and scale `q * α`; given `θ`, the `λ_c` are
distributed by `cellKernel σ C θ`, independent gamma with shape `σ⁻²` and scale `θ * σ²` for
`θ > 0`; given `(θ, λ)`, the `K_c` are independent Poisson with means `s_c * λ_c`.

1. For `σ > 0` and size factors `s_c > 0` of `C` cells, write `μ = (∑ c, s_c) * q`. Then
   `E θ = q` and `Var θ = α * q²`; for every `t > 0` and cell `c`, `cellKernel σ C t` gives `λ_c`
   mean `t` and variance `σ² * t²`; `E (∑ c, K_c) = μ`; and
   `Var (∑ c, K_c) = μ + (α + σ² * (1 + α) * (∑ c, s_c²) / (∑ c, s_c)²) * μ²`.
2. Many cells: let `s C : Fin C → ℝ` be positive size factors for each `C`, with
   `C⁻¹ * ∑ c, s C c → k₁ > 0` and `C⁻¹ * ∑ c, (s C c)² → k₂` as `C → ∞`. Then the ratio
   `ρ_C = (∑ c, (s C c)²) / (∑ c, s C c)²` is `O(1 / C)`, and `C * ρ_C → k₂ / k₁²`. For `σ > 0`
   and random variables following the model with `C` cells and size factors `s C`, for each `C`,
   with `μ_C = (∑ c, s C c) * q`: `(Var (∑ c, K_c) - μ_C) / μ_C² - α → 0`, that is,
   `Var (∑ c, K_c) = μ_C + (α + o(1)) * μ_C²`.
3. Vanishing cell-level variance: for size factors `s_c > 0` of `C` cells, `μ = (∑ c, s_c) * q`,
   and random variables following the model at each `σ > 0`, the pseudobulk count `∑ c, K_c`
   converges in distribution, as `σ → 0⁺`, to the negative binomial law with size `α⁻¹` and
   mean `μ` (variance `μ + α * μ²`): `E f(∑ c, K_c) → ∫ f dNB` for every bounded continuous
   `f : ℕ → ℝ`.

Thurman, Ratcliff, Chimenti and Pezzulo, Bioinformatics 37 (2021), 3243–3251, Section 2.1 (the
model) and Section 2.2 (Theorem 1 and its proof). -/
theorem threeStageLaw_pseudobulk {R : ℕ} {α q : ℝ} (hα : 0 < α) (x β : Fin R → ℝ)
    (hq : q = Real.exp (∑ r, x r * β r)) :
    (∀ {C : ℕ} {σ : ℝ} {s : Fin C → ℝ}, 0 < σ → (∀ c, 0 < s c) →
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {θ : Ω → ℝ} {l : Ω → Fin C → ℝ}
        {K : Ω → Fin C → ℕ}, HasLaw (fun ω => ((θ ω, l ω), K ω)) (threeStageLaw α q σ s) P →
        P[θ] = q ∧ Var[θ; P] = α * q ^ 2 ∧
        (∀ t, 0 < t → ∀ c, ∫ v, v c ∂cellKernel σ C t = t ∧
          Var[fun v : Fin C → ℝ => v c; cellKernel σ C t] = σ ^ 2 * t ^ 2) ∧
        P[fun ω => ∑ c, (K ω c : ℝ)] = (∑ c, s c) * q ∧
        Var[fun ω => ∑ c, (K ω c : ℝ); P] = (∑ c, s c) * q +
          (α + σ ^ 2 * (1 + α) * ((∑ c, s c ^ 2) / (∑ c, s c) ^ 2)) * ((∑ c, s c) * q) ^ 2) ∧
    (∀ {s : ∀ C : ℕ, Fin C → ℝ} {k₁ k₂ : ℝ}, (∀ C c, 0 < s C c) → 0 < k₁ →
      Tendsto (fun C : ℕ => (C : ℝ)⁻¹ * ∑ c, s C c) atTop (𝓝 k₁) →
      Tendsto (fun C : ℕ => (C : ℝ)⁻¹ * ∑ c, s C c ^ 2) atTop (𝓝 k₂) →
      (fun C : ℕ => (∑ c, s C c ^ 2) / (∑ c, s C c) ^ 2) =O[atTop] (fun C : ℕ => (C : ℝ)⁻¹) ∧
      Tendsto (fun C : ℕ => C * ((∑ c, s C c ^ 2) / (∑ c, s C c) ^ 2)) atTop
        (𝓝 (k₂ / k₁ ^ 2)) ∧
      ∀ {σ : ℝ}, 0 < σ →
        ∀ {Ω : ℕ → Type u} [∀ C, MeasurableSpace (Ω C)] {P : ∀ C, Measure (Ω C)}
          {θ : ∀ C, Ω C → ℝ} {l : ∀ C, Ω C → Fin C → ℝ} {K : ∀ C, Ω C → Fin C → ℕ},
          (∀ C, HasLaw (fun ω => ((θ C ω, l C ω), K C ω)) (threeStageLaw α q σ (s C)) (P C)) →
          Tendsto (fun C : ℕ => (Var[fun ω => ∑ c, (K C ω c : ℝ); P C] - (∑ c, s C c) * q) /
            ((∑ c, s C c) * q) ^ 2 - α) atTop (𝓝 0)) ∧
    (∀ {C : ℕ} {s : Fin C → ℝ}, (∀ c, 0 < s c) →
      ∀ {Ω : ℝ → Type u} [∀ σ, MeasurableSpace (Ω σ)] {P : ∀ σ, Measure (Ω σ)}
        {θ : ∀ σ, Ω σ → ℝ} {l : ∀ σ, Ω σ → Fin C → ℝ} {K : ∀ σ, Ω σ → Fin C → ℕ},
        (∀ σ, 0 < σ → HasLaw (fun ω => ((θ σ ω, l σ ω), K σ ω)) (threeStageLaw α q σ s) (P σ)) →
        ∀ f : ℕ →ᵇ ℝ, Tendsto (fun σ => ∫ ω, f (∑ c, K σ ω c) ∂P σ) (𝓝[>] 0)
          (𝓝 (∫ n, f n ∂negBinomialMeasure α⁻¹ ((∑ c, s c) * q)))) := by
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  refine ⟨fun hσ hs _ _ _ _ _ _ h => ?_, ?_, ?_⟩
  · have hθ := hasLaw_subject_of_hasLaw hα hq0 hσ.ne' h
    refine ⟨?_, ?_, fun t ht c => ⟨integral_cellKernel hσ.ne' ht c,
      variance_cellKernel hσ.ne' ht c⟩,
      mean_variance_of_hasLaw hα hq0 hσ.ne' (fun c => (hs c).le) h⟩
    · rw [hθ.integral_eq, integral_id_subjectLaw hα hq0]
    · rw [hθ.variance_eq, variance_id_subjectLaw hα hq0]
  · intro s k₁ k₂ hs hk₁ h₁ h₂
    have h₁' : Tendsto (fun C : ℕ => (∑ c, s C c) / C) atTop (𝓝 k₁) := by
      simpa only [inv_mul_eq_div] using h₁
    have h₂' : Tendsto (fun C : ℕ => (∑ c, s C c ^ 2) / C) atTop (𝓝 k₂) := by
      simpa only [inv_mul_eq_div] using h₂
    refine ⟨isBigO_ratio hk₁ h₁' h₂', tendsto_mul_ratio hk₁ h₁' h₂', ?_⟩
    intro σ hσ Ω _ P θ l K h
    have hlim := (tendsto_ratio hk₁ h₁' h₂').const_mul (σ ^ 2 * (1 + α))
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with C hC
    have : Nonempty (Fin C) := ⟨⟨0, hC⟩⟩
    have hS : 0 < ∑ c, s C c := Finset.sum_pos (fun c _ => hs C c) Finset.univ_nonempty
    rw [(mean_variance_of_hasLaw hα hq0 hσ.ne' (fun c => (hs C c).le) (h C)).2]
    have hμ : (∑ c, s C c) * q ≠ 0 := (mul_pos hS hq0).ne'
    field_simp
    ring
  · intro C s hs Ω _ P θ l K h f
    have hf : ∀ n, |f n| ≤ ‖f‖ := fun n => (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm n)
    refine (tendsto_integral_threeStageLaw hα hq0 (fun c => (hs c).le) hf).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hfm : StronglyMeasurable fun x : (ℝ × (Fin C → ℝ)) × (Fin C → ℕ) => f (∑ c, x.2 c) :=
      ((measurable_of_countable f).comp (by fun_prop)).stronglyMeasurable
    exact ((h σ hσ).integral_comp hfm.aestronglyMeasurable).symm

end Domains.Biology.Omics.PseudobulkGammaPoisson
