/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace MathlibExt.Probability.Statistics.HCR

variable {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- **Pearson divergence.** For probability laws $Q$ and $P$ with $Q\ll P$, the Pearson
divergence is the extended variance under $P$ of the likelihood ratio $dQ/dP$. It is infinite
if $Q$ is not absolutely continuous with respect to $P$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §7.13 and §29.1.1, equation (29.2), for probability laws. -/
noncomputable def pearson (Q P : Measure Ω) : ℝ≥0∞ :=
  if Q ≪ P then evariance (fun x => (Q.rnDeriv P x).toReal) P else ∞

private theorem sq_cov_le {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    covariance X Y P ^ 2 ≤ variance X P * variance Y P := by
  have h (t : ℝ) : 0 ≤ variance Y P * (t * t) + (2 * covariance X Y P) * t + variance X P := by
    have hv := variance_nonneg (X + t • Y) P
    rw [variance_add hx (hy.const_smul t), covariance_smul_right, variance_smul] at hv
    linarith only [hv]
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

private theorem pair {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel Ω ℝ) [IsMarkovKernel K] :
    ENNReal.ofReal (((∫ z : Ω × ℝ, z.2 ∂(Q ⊗ₘ K)) - ∫ z : Ω × ℝ, z.2 ∂(P ⊗ₘ K)) ^ 2) /
      pearson Q P ≤ evariance Prod.snd (P ⊗ₘ K) := by
  classical
  by_cases ac : Q ≪ P
  swap
  · simp [pearson, ac]
  rw [pearson, ite_eq_left ac]
  let L (x : Ω) := (Q.rnDeriv P x).toReal
  have hm : Measurable L := (Q.measurable_rnDeriv P).ennreal_toReal
  by_cases hl : MemLp L 2 P
  swap
  · simp only [show evariance (fun x => (Q.rnDeriv P x).toReal) P = ∞ from
        evariance_eq_top hm.aestronglyMeasurable hl, ENNReal.div_top, zero_le]
  by_cases hx : MemLp (Prod.snd : Ω × ℝ → ℝ) 2 (P ⊗ₘ K)
  swap
  · rw [evariance_eq_top measurable_snd.aestronglyMeasurable hx]; exact le_top
  have mp : MeasurePreserving Prod.fst (P ⊗ₘ K) P := ⟨measurable_fst, Measure.fst_compProd P K⟩
  have hl' := hl.comp_measurePreserving mp
  have eqL := rnDeriv_measure_compProd_left Q P K
  have mean : ∫ z, (L ∘ Prod.fst) z ∂(P ⊗ₘ K) = 1 := by
    change (∫ z : Ω × ℝ, L z.1 ∂(P ⊗ₘ K)) = 1
    rw [← integral_map mp.aemeasurable hm.aestronglyMeasurable, mp.map_eq]
    simpa [L] using Measure.integral_toReal_rnDeriv ac
  have mult : (∫ z : Ω × ℝ, L z.1 * z.2 ∂(P ⊗ₘ K)) =
      ∫ z : Ω × ℝ, z.2 ∂(Q ⊗ₘ K) := by
    rw [← integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_compProd_left_iff.mpr ac :
      Q ⊗ₘ K ≪ P ⊗ₘ K)]
    apply integral_congr_ae
    filter_upwards [eqL] with z hz
    simp [L, hz]
  have bound := sq_cov_le hl' hx
  rw [covariance_eq_sub hl' hx, mean, one_mul] at bound
  simp only [Pi.mul_apply, Function.comp_apply, mult] at bound
  have vv : variance (L ∘ Prod.fst) (P ⊗ₘ K) = variance L P := by
    rw [← variance_map hm.aemeasurable mp.aemeasurable, mp.map_eq]
  rw [vv] at bound
  change _ / evariance L P ≤ _
  rw [← ofReal_variance hl, ← ofReal_variance hx]
  rcases (variance_nonneg L P).eq_or_lt with hz | hp
  · rw [← hz, zero_mul] at bound
    simp [← hz, le_antisymm bound (sq_nonneg _)]
  · rw [ENNReal.div_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (variance_nonneg _ _), mul_comm]
    exact ENNReal.ofReal_le_ofReal bound

private theorem risk {μ : Measure Ω} [IsProbabilityMeasure μ] (T : Ω → ℝ) (hm : Measurable T)
    (a : ℝ) : evariance T μ ≤ ∫⁻ x, ENNReal.ofReal ((T x - a) ^ 2) ∂μ := by
  by_cases h : (∫⁻ x, ENNReal.ofReal ((T x - a) ^ 2) ∂μ) = ∞
  · rw [h]; exact le_top
  have hnn : 0 ≤ᵐ[μ] fun x => (T x - a) ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun x => (T x - a) ^ 2) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 (lt_top_iff_ne_top.mpr h)⟩
  have hta : MemLp (fun x => T x - a) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hi
  have ht : MemLp T 2 μ := by
    convert hta.add (memLp_const a) using 1
    funext x; exact (sub_add_cancel (T x) a).symm
  rw [← ofReal_variance ht, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← variance_sub_const hm.aestronglyMeasurable a]
  exact variance_le_expectation_sq (hm.sub measurable_const).aestronglyMeasurable

/-- **Hammersley–Chapman–Robbins bound.** A common Markov kernel produces a real-valued estimate
from the observation. At parameter $t$, its squared-error risk for the scalar target $g(t)$ is
at least its variance, which is at least the supremum of
$(\mathbb E_s T-\mathbb E_t T)^2/\chi^2(P_s\Vert P_t)$ over $s\ne t$. The means are assumed to
exist so the integrals are genuine expectations;
the proof does not use this assumption. Loss, variance and divergence can be infinite.
Non-dominated alternatives
contribute zero, as do identical observation laws. There is no unbiasedness assumption.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §29.1.1, Theorem 29.1, equation (29.2), for estimation of the
parameter itself. The arbitrary index type and real-valued target here generalize that
statement. -/
theorem hammersley_chapman_robbins {Θ : Type*} (P : Θ → Measure Ω) [∀ t, IsProbabilityMeasure (P t)]
    (K : Kernel Ω ℝ) [IsMarkovKernel K] (g : Θ → ℝ) (t : Θ)
    (_means : ∀ s, Integrable (Prod.snd : Ω × ℝ → ℝ) (P s ⊗ₘ K)) :
    (⨆ s : {s : Θ // s ≠ t}, ENNReal.ofReal
      (((∫ z : Ω × ℝ, z.2 ∂(P s ⊗ₘ K)) - ∫ z : Ω × ℝ, z.2 ∂(P t ⊗ₘ K)) ^ 2) /
        pearson (P s) (P t)) ≤ evariance Prod.snd (P t ⊗ₘ K) ∧
    evariance Prod.snd (P t ⊗ₘ K) ≤ ∫⁻ z : Ω × ℝ, ENNReal.ofReal ((z.2 - g t) ^ 2) ∂(P t ⊗ₘ K) :=
  ⟨iSup_le fun s => pair (P := P t) (Q := P s) K, risk _ measurable_snd _⟩

theorem unbiased_bound {Θ : Type*} (P : Θ → Measure Ω) [∀ t, IsProbabilityMeasure (P t)]
    (K : Kernel Ω ℝ) [IsMarkovKernel K] (g : Θ → ℝ) (t : Θ)
    (means : ∀ s, Integrable (Prod.snd : Ω × ℝ → ℝ) (P s ⊗ₘ K))
    (unbiased : ∀ s, (∫ z : Ω × ℝ, z.2 ∂(P s ⊗ₘ K)) = g s) :
    (⨆ s : {s : Θ // s ≠ t}, ENNReal.ofReal ((g s - g t) ^ 2) / pearson (P s) (P t)) ≤
      evariance Prod.snd (P t ⊗ₘ K) := by
  simpa only [unbiased] using (hammersley_chapman_robbins P K g t means).1

end MathlibExt.Probability.Statistics.HCR
