/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CLRRegression
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The target and sampling variance of a taxon's CLR regression coefficient

In the LinDA design, `z = (u, 1, c)` and `θ i = (αᵢ, βᵢ)`: the first column is the exposure,
followed by the intercept and adjustment covariates. We allow the columns to have arbitrary
finite labels and select the exposure by its label `k`. Taxon averages `𝔼 j, ...` are finite
arithmetic means. Integrals, covariances and variances instead use the error law for a fixed
design. A sample's common log total cancels before either of these sampling moments is taken.

Source: H. Zhou, K. He, J. Chen and X. Zhang, “LinDA: linear models for differential abundance
analysis of microbiome compositional data”, *Genome Biology* 23, 95 (2022), Methods, Eqs. (1)–(5).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.CLRRegressionBias

open Finset Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Omics.Normalization MathlibExt.Probability.Statistics.LinearModel
open Domains.Biology.Omics.CLRRegression
open scoped BigOperators

variable {T K S Ω : Type*} [Fintype T] [Fintype K]

/-- One sample in the taxon-abundance regression. For positive absolute abundances `X` and
positive observed counts `Y` on a finite taxon set, every taxon's log absolute abundance is the
fixed design row `z` dotted with its coefficient vector plus its model error `δ`. Its observed log
proportion equals its absolute log proportion plus its observation error `e`. Counts are treated
as positive real values. This predicate imposes no distribution on either error.
Source: Zhou et al., *LinDA* (2022), Methods, Eqs. (1)–(3); the Lean predicate packages the two
source model equations. -/
def FitsAbundances (X Y : PosComposition T) (z : K → ℝ) (θ : T → K → ℝ) (δ e : T → ℝ) : Prop :=
  (∀ j, Real.log (X.1 j) = z ⬝ᵥ θ j + δ j) ∧
  (∀ j, Real.log (Y.1 j / ∑ l, Y.1 l) = Real.log (X.1 j / ∑ l, X.1 l) + e j)

/-- For a taxon `i` in a sample satisfying `FitsAbundances`, its observed log count relative to
the geometric mean of all observed counts equals its CLR coordinate. This is the design row dotted
with the taxon's coefficients minus their across-taxon means, plus its combined model and
observation error minus the across-taxon mean of those combined errors. All counts and absolute
abundances are positive; no moment hypotheses are needed.
Source: Zhou et al., *LinDA* (2022), Methods, Eqs. (2)–(4), for the geometric-mean response and
centered model. The equality with the log-centered CLR implementation is derived here. -/
theorem geometricMean_clr_regression {X Y : PosComposition T} {z : K → ℝ} {θ : T → K → ℝ}
    {δ e : T → ℝ} (h : FitsAbundances X Y z θ δ e) (i : T) :
    Real.log (Y.1 i / (∏ j, Y.1 j) ^ (1 / (Fintype.card T : ℝ))) = clr Y i ∧
      clr Y i = z ⬝ᵥ (fun k ↦ θ i k - (𝔼 j, θ j k)) +
        ((δ i + e i) - (𝔼 j, (δ j + e j))) := by
  refine ⟨?_, clr_eq_centered_regression X Y z θ δ e h.2 h.1 i⟩
  have hp : 0 < ∏ j, Y.1 j := prod_pos fun j _ ↦ Y.2 j
  rw [Real.log_div (Y.2 i).ne' (Real.rpow_pos_of_pos hp _).ne', Real.log_rpow hp,
    Real.log_prod fun j _ ↦ (Y.2 j).ne', clr]
  ring

variable [Fintype S] [DecidableEq S] [DecidableEq K] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Matrix S K ℝ} {θ : T → K → ℝ} {X Y : Ω → S → PosComposition T}
  {δ e : Ω → S → T → ℝ}

/-- Fix a finite design `Z` with invertible Gram matrix, a taxon `i`, and a column `k`. Suppose
that almost surely every sample satisfies `FitsAbundances` with row `Z s`, and that at each sample
the combined error for `i` minus the across-taxon mean combined error is integrable and mean zero
under the fixed-design probability law. Write `a` for the expectation of coefficient `k` fitted by
OLS to the observed CLR of `i` and `m` for the across-taxon mean of coefficient `k`. Then `a` is
`θ i k - m`, its bias relative to `θ i k` is `-m`, and its zero target is exactly `θ i k = m`.
The fit is unbiased for the absolute coefficient exactly when `m = 0`.
Source: Zhou et al., *LinDA* (2022), Methods, Eqs. (4)–(5), for the centered target and signed
bias. The two equivalences are derived here from the signed bias identity. -/
theorem clrCoefficient_target_and_null (hZ : IsUnit (Zᵀ * Z))
    (h : ∀ᵐ ω ∂μ, ∀ s, FitsAbundances (X ω s) (Y ω s) (Z s) θ (δ ω s) (e ω s)) (i : T) (k : K) :
    let r := fun ω s ↦ (δ ω s i + e ω s i) - (𝔼 j, (δ ω s j + e ω s j))
    let m := 𝔼 j, θ j k
    let a := ∫ ω, olsEstimator Z (fun s ↦ clr (Y ω s) i) k ∂μ
    (∀ s, Integrable (fun ω ↦ r ω s) μ) → (∀ s, (∫ ω, r ω s ∂μ) = 0) →
      a = θ i k - m ∧ a - θ i k = -m ∧ (a = 0 ↔ θ i k = m) ∧ (a = θ i k ↔ m = 0) := by
  intro r m a hint hmean
  have hb : a - θ i k = -m := integral_olsEstimator_clr_sub_coef Z hZ X Y θ δ e
    (h.mono fun ω hw s ↦ (hw s).2) (h.mono fun ω hw s ↦ (hw s).1) i k hint hmean
  refine ⟨by linarith, hb, ?_, ?_⟩ <;> constructor <;> intro he <;> linarith

/-- For finite taxa, samples and design columns, fix a design `Z` with invertible Gram matrix,
a taxon `i`, a column `k`, and a reference sample `s₀`. Assume almost surely every sample satisfies
`FitsAbundances`. For taxon `i`, let `r_s` be its combined model and observation error minus that
sample's across-taxon mean combined error. Assume the `r_s` are square-integrable and their
covariances are zero at distinct samples and equal to `Var(r_s₀)` on the diagonal, under the
fixed-design probability law. Then the variance of the observed CLR OLS coefficient at `k` is
`(ρ / n) Var(r_s₀)`, where `n` is the sample count and `ρ` is entry `(k,k)` of the inverse of
`(1/n) ZᵀZ`. The exposure coefficient uses the exposure column. No mean-zero assumption is needed.
Source: Zhou et al., *LinDA* (2022), Methods, “OLS estimation”: the unnumbered conditional-variance
display immediately after Eq. (5) and the normalized Gram factor in the following sentence.
The fixed-design result under the stated moment assumptions is derived here. -/
theorem variance_clrCoefficient (hZ : IsUnit (Zᵀ * Z))
    (h : ∀ᵐ ω ∂μ, ∀ s, FitsAbundances (X ω s) (Y ω s) (Z s) θ (δ ω s) (e ω s))
    (i : T) (k : K) (s₀ : S) :
    let r := fun ω s ↦ (δ ω s i + e ω s i) - (𝔼 j, (δ ω s j + e ω s j))
    let v := Var[fun ω ↦ r ω s₀; μ]
    let n := (Fintype.card S : ℝ)
    let ρ := (n⁻¹ • (Zᵀ * Z))⁻¹ k k
    (∀ s, MemLp (fun ω ↦ r ω s) 2 μ) →
      (∀ s t, cov[fun ω ↦ r ω s, fun ω ↦ r ω t; μ] = if s = t then v else 0) →
      Var[fun ω ↦ olsEstimator Z (fun s ↦ clr (Y ω s) i) k; μ] = ρ / n * v := by
  intro r v n ρ hL2 hcov
  let b := fun a ↦ θ i a - (𝔼 j, θ j a)
  have hresp : ∀ᵐ ω ∂μ, (fun s ↦ clr (Y ω s) i) = Z *ᵥ b + r ω := by
    filter_upwards [h] with ω hw
    funext s
    exact clr_eq_centered_regression _ _ _ _ _ _ (hw s).2 (hw s).1 i
  have hmem : MemLp (fun ω ↦ olsEstimator Z (Z *ᵥ b + r ω) k) 2 μ := by
    simp_rw [olsEstimator_add hZ, Pi.add_apply, mulVec, dotProduct]
    exact (memLp_const _).add (memLp_finsetSum _ fun s _ ↦ (hL2 s).const_mul _)
  have hv : (√v) ^ 2 = v := Real.sq_sqrt (variance_nonneg _ _)
  have hc := covariance_olsEstimator hZ b (√v) hL2 (by simpa only [hv] using hcov) k k
  have : Nonempty S := ⟨s₀⟩
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : (n⁻¹ • (Zᵀ * Z))⁻¹ = n • (Zᵀ * Z)⁻¹ := by
    simpa [Units.smul_def] using Matrix.inv_smul' (Zᵀ * Z) (Units.mk0 n⁻¹ (inv_ne_zero hn))
      ((Matrix.isUnit_iff_isUnit_det _).mp hZ)
  rw [variance_congr (hresp.mono fun ω hw ↦ congrArg (fun y ↦ olsEstimator Z y k) hw),
    ← covariance_self hmem.aemeasurable, hc, hv]
  dsimp only [ρ]
  rw [hinv, Matrix.smul_apply, smul_eq_mul]
  field_simp

end Domains.Biology.Bioinformatics.CLRRegressionBias
