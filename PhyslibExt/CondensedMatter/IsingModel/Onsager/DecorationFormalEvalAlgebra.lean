/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationFormalSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Algebra.Field

/-!

# Evaluating multivariate power series at weights

Absolutely convergent evaluation of multivariate formal power series: products, powers and the
exponential substitution.

## i. Overview

A multivariate formal power series is evaluated at weights `w` by `∑_m coeff_m · w^m` when this sum
converges absolutely. Under absolute convergence, evaluation is multiplicative, so it commutes with
powers, and the exponential of a series with zero constant term evaluates to the exponential of the
evaluation. This turns identities of formal series into identities of the corresponding analytic
functions.

## ii. Key results

- `ons_mvMonomialValue` : the monomial `w^m`
- `ons_MvSeriesEvalSummable` : absolute summability of an evaluation
- `ons_mvSeriesEval_mul` : evaluation is multiplicative
- `ons_mvSeriesEval_subst_exp` : evaluation of the formal exponential

## iii. Table of contents

- A. Monomials
- B. Products
- C. Powers
- D. The exponential

## iv. References

- None; the material is standard.

-/

@[expose] public section

namespace StatMech.Onsager

open BigOperators Finset

/-! ## A. Monomials -/

/-- The value `∏_e w_e ^ {m e}` of the monomial with exponent `m` at weights `w`. -/
noncomputable def ons_mvMonomialValue
    {E : Type*} (weight : E → ℂ) (m : E →₀ ℕ) : ℂ :=
  m.prod fun edge n ↦ weight edge ^ n

lemma ons_mvMonomialValue_add
    {E : Type*} [DecidableEq E] (weight : E → ℂ)
    (m n : E →₀ ℕ) :
    ons_mvMonomialValue weight (m + n) =
      ons_mvMonomialValue weight m * ons_mvMonomialValue weight n := by
  unfold ons_mvMonomialValue
  apply Finsupp.prod_add_index
  · intro edge hedge
    simp
  · intro edge hedge a b
    rw [pow_add]

lemma ons_mvSeriesEval_eq
    {E : Type*} (series : MvPowerSeries E ℂ) (weight : E → ℂ) :
    ons_mvSeriesEval series weight =
      ∑' m : E →₀ ℕ,
        MvPowerSeries.coeff m series * ons_mvMonomialValue weight m := by
  rfl

/-- Absolute summability of `∑_m coeff_m · w^m`. -/
def ons_MvSeriesEvalSummable
    {E : Type*} (series : MvPowerSeries E ℂ) (weight : E → ℂ) : Prop :=
  Summable fun m : E →₀ ℕ ↦
    ‖MvPowerSeries.coeff m series * ons_mvMonomialValue weight m‖

/-! ## B. Products -/

/-- For a type `E` with decidable equality, the coefficient of `f * g` at `m` times the
monomial `w^m` is the Cauchy product
`∑_{p.1 + p.2 = m} (coeff_{p.1} f · w^{p.1}) · (coeff_{p.2} g · w^{p.2})`. -/
private lemma ons_coeff_mul_mul_mvMonomialValue
    {E : Type*} [DecidableEq E]
    (f g : MvPowerSeries E ℂ) (weight : E → ℂ) (m : E →₀ ℕ) :
    MvPowerSeries.coeff m (f * g) * ons_mvMonomialValue weight m =
      ∑ p ∈ HasAntidiagonal.antidiagonal m,
        (MvPowerSeries.coeff p.1 f * ons_mvMonomialValue weight p.1) *
          (MvPowerSeries.coeff p.2 g * ons_mvMonomialValue weight p.2) := by
  have hrescale : ∀ (s : MvPowerSeries E ℂ) (n : E →₀ ℕ),
      MvPowerSeries.coeff n (MvPowerSeries.rescale weight s) =
        MvPowerSeries.coeff n s * ons_mvMonomialValue weight n := fun s n ↦ by
    rw [MvPowerSeries.coeff_rescale, mul_comm]
    rfl
  have h := congrArg (MvPowerSeries.coeff m) (map_mul (MvPowerSeries.rescale weight) f g)
  rw [MvPowerSeries.coeff_mul] at h
  simpa only [hrescale] using h

lemma ons_MvSeriesEvalSummable.mul
    {E : Type*} [DecidableEq E]
    {f g : MvPowerSeries E ℂ} {weight : E → ℂ}
    (hf : ons_MvSeriesEvalSummable f weight)
    (hg : ons_MvSeriesEvalSummable g weight) :
    ons_MvSeriesEvalSummable (f * g) weight := by
  let F := fun m : E →₀ ℕ ↦
    ‖MvPowerSeries.coeff m f * ons_mvMonomialValue weight m‖
  let G := fun m : E →₀ ℕ ↦
    ‖MvPowerSeries.coeff m g * ons_mvMonomialValue weight m‖
  have hprod : Summable fun p : (E →₀ ℕ) × (E →₀ ℕ) ↦
      F p.1 * G p.2 :=
    Summable.mul_of_nonneg hf hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  apply Summable.of_nonneg_of_le
    (fun m ↦ norm_nonneg _)
    (fun m ↦ ?_) (summable_sum_mul_antidiagonal_of_summable_mul hprod)
  rw [ons_coeff_mul_mul_mvMonomialValue]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ norm_mul _ _)

lemma ons_mvSeriesEval_mul
    {E : Type*} [DecidableEq E]
    {f g : MvPowerSeries E ℂ} {weight : E → ℂ}
    (hf : ons_MvSeriesEvalSummable f weight)
    (hg : ons_MvSeriesEvalSummable g weight) :
    ons_mvSeriesEval (f * g) weight =
      ons_mvSeriesEval f weight * ons_mvSeriesEval g weight := by
  let F := fun m : E →₀ ℕ ↦
    MvPowerSeries.coeff m f * ons_mvMonomialValue weight m
  let G := fun m : E →₀ ℕ ↦
    MvPowerSeries.coeff m g * ons_mvMonomialValue weight m
  have hF : Summable F := Summable.of_norm hf
  have hG : Summable G := Summable.of_norm hg
  have hFnorm : Summable fun m ↦ ‖F m‖ := hf
  have hGnorm : Summable fun m ↦ ‖G m‖ := hg
  have hprod : Summable fun p : (E →₀ ℕ) × (E →₀ ℕ) ↦
      F p.1 * G p.2 :=
    summable_mul_of_summable_norm hFnorm hGnorm
  rw [ons_mvSeriesEval_eq, ons_mvSeriesEval_eq, ons_mvSeriesEval_eq,
    hF.tsum_mul_tsum_eq_tsum_sum_antidiagonal hG hprod]
  exact tsum_congr fun m ↦ ons_coeff_mul_mul_mvMonomialValue f g weight m

/-- The sum `∑_m ‖coeff_m · w^m‖` of absolute values. -/
noncomputable def ons_mvSeriesEvalNorm
    {E : Type*} (series : MvPowerSeries E ℂ) (weight : E → ℂ) : ℝ :=
  ∑' m : E →₀ ℕ,
    ‖MvPowerSeries.coeff m series * ons_mvMonomialValue weight m‖

lemma ons_mvSeriesEvalNorm_mul_le
    {E : Type*} [DecidableEq E]
    {f g : MvPowerSeries E ℂ} {weight : E → ℂ}
    (hf : ons_MvSeriesEvalSummable f weight)
    (hg : ons_MvSeriesEvalSummable g weight) :
    ons_mvSeriesEvalNorm (f * g) weight ≤
      ons_mvSeriesEvalNorm f weight * ons_mvSeriesEvalNorm g weight := by
  let F := fun m : E →₀ ℕ ↦
    ‖MvPowerSeries.coeff m f * ons_mvMonomialValue weight m‖
  let G := fun m : E →₀ ℕ ↦
    ‖MvPowerSeries.coeff m g * ons_mvMonomialValue weight m‖
  have hF : Summable F := hf
  have hG : Summable G := hg
  have hprod : Summable fun p : (E →₀ ℕ) × (E →₀ ℕ) ↦
      F p.1 * G p.2 :=
    hF.mul_of_nonneg hG (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hmajor : Summable fun m : E →₀ ℕ ↦
      ∑ p ∈ HasAntidiagonal.antidiagonal m, F p.1 * G p.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hmul := hf.mul hg
  unfold ons_mvSeriesEvalNorm
  calc
    (∑' m : E →₀ ℕ,
        ‖MvPowerSeries.coeff m (f * g) *
          ons_mvMonomialValue weight m‖) ≤
        ∑' m : E →₀ ℕ,
          ∑ p ∈ HasAntidiagonal.antidiagonal m, F p.1 * G p.2 := by
      apply Summable.tsum_le_tsum _ hmul hmajor
      intro m
      rw [ons_coeff_mul_mul_mvMonomialValue]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ norm_mul _ _)
    _ = (∑' m, F m) * ∑' m, G m :=
      (hF.tsum_mul_tsum_eq_tsum_sum_antidiagonal hG hprod).symm

lemma ons_MvSeriesEvalSummable.one
    {E : Type*} [DecidableEq E] (weight : E → ℂ) :
    ons_MvSeriesEvalSummable (1 : MvPowerSeries E ℂ) weight := by
  apply summable_of_ne_finset_zero (s := {0})
  intro m hm
  simp only [Finset.mem_singleton] at hm
  rw [MvPowerSeries.coeff_one]
  simp [hm]

@[simp] lemma ons_mvSeriesEval_one
    {E : Type*} [DecidableEq E] (weight : E → ℂ) :
    ons_mvSeriesEval (1 : MvPowerSeries E ℂ) weight = 1 := by
  simpa using ons_mvSeriesEval_coe (1 : MvPolynomial E ℂ) weight

@[simp] lemma ons_mvSeriesEvalNorm_one
    {E : Type*} [DecidableEq E] (weight : E → ℂ) :
    ons_mvSeriesEvalNorm (1 : MvPowerSeries E ℂ) weight = 1 := by
  unfold ons_mvSeriesEvalNorm
  rw [tsum_eq_sum (s := {0})]
  · simp [ons_mvMonomialValue]
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    rw [MvPowerSeries.coeff_one]
    simp [hm]

/-! ## C. Powers -/

lemma ons_MvSeriesEvalSummable.pow
    {E : Type*} [DecidableEq E]
    {f : MvPowerSeries E ℂ} {weight : E → ℂ}
    (hf : ons_MvSeriesEvalSummable f weight) (n : ℕ) :
    ons_MvSeriesEvalSummable (f ^ n) weight := by
  induction n with
  | zero => simpa using ons_MvSeriesEvalSummable.one weight
  | succ n ih =>
      rw [pow_succ]
      exact ih.mul hf

lemma ons_mvSeriesEval_pow
    {E : Type*} [DecidableEq E]
    {f : MvPowerSeries E ℂ} {weight : E → ℂ}
    (hf : ons_MvSeriesEvalSummable f weight) (n : ℕ) :
    ons_mvSeriesEval (f ^ n) weight = ons_mvSeriesEval f weight ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ons_mvSeriesEval_mul (hf.pow n) hf, ih, pow_succ]

lemma ons_mvSeriesEvalNorm_pow_le
    {E : Type*} [DecidableEq E]
    {f : MvPowerSeries E ℂ} {weight : E → ℂ}
    (hf : ons_MvSeriesEvalSummable f weight) (n : ℕ) :
    ons_mvSeriesEvalNorm (f ^ n) weight ≤
      ons_mvSeriesEvalNorm f weight ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ons_mvSeriesEvalNorm_mul_le (hf.pow n) hf).trans
        (mul_le_mul_of_nonneg_right ih (by
          unfold ons_mvSeriesEvalNorm
          exact tsum_nonneg fun _ ↦ norm_nonneg _))

/-! ## D. The exponential -/

lemma ons_powerSeries_exp_coeff_complex (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.exp ℂ) =
      (1 : ℂ) / (n.factorial : ℂ) := by
  rw [PowerSeries.coeff_exp]
  push_cast
  rfl

/-- Absolutely convergent expansion of the exponential substitution: for a type `E` with
decidable equality, if `f` can be substituted into a power series and `∑_m ‖coeff_m f · w^m‖`
converges, then the family
`(n, m) ↦ coeff_m (f^n) · w^m / n!` is absolutely summable, and for every `m`,
`coeff_m (exp f) · w^m = ∑_n coeff_m (f^n) · w^m / n!`. -/
private lemma ons_subst_exp_expansion
    {E : Type*} [DecidableEq E]
    (f : MvPowerSeries E ℂ) (weight : E → ℂ)
    (hsubst : PowerSeries.HasSubst f)
    (hf : ons_MvSeriesEvalSummable f weight) :
    (Summable fun p : ℕ × (E →₀ ℕ) ↦
      ‖(MvPowerSeries.coeff p.2 (f ^ p.1) * ons_mvMonomialValue weight p.2) /
        (p.1.factorial : ℂ)‖) ∧
    ∀ m : E →₀ ℕ,
      MvPowerSeries.coeff m (PowerSeries.subst f (PowerSeries.exp ℂ)) *
          ons_mvMonomialValue weight m =
        ∑' n : ℕ, (MvPowerSeries.coeff m (f ^ n) * ons_mvMonomialValue weight m) /
          (n.factorial : ℂ) := by
  let H := fun n : ℕ ↦ fun m : E →₀ ℕ ↦
    (MvPowerSeries.coeff m (f ^ n) * ons_mvMonomialValue weight m) /
      (n.factorial : ℂ)
  have hfixed : ∀ n, Summable fun m ↦ ‖H n m‖ := by
    intro n
    have hpow := hf.pow n
    have hdiv := hpow.div_const (n.factorial : ℝ)
    simpa only [H, norm_div, Complex.norm_natCast] using hdiv
  have hnormSum : ∀ n,
      (∑' m, ‖H n m‖) =
        ons_mvSeriesEvalNorm (f ^ n) weight / (n.factorial : ℝ) := by
    intro n
    unfold ons_mvSeriesEvalNorm
    simp only [H, norm_div, Complex.norm_natCast]
    rw [tsum_div_const]
  have houter : Summable fun n ↦ ∑' m, ‖H n m‖ := by
    apply Summable.of_nonneg_of_le
      (fun n ↦ tsum_nonneg fun m ↦ norm_nonneg (H n m))
      (fun n ↦ ?_)
      (Real.summable_pow_div_factorial
        (ons_mvSeriesEvalNorm f weight))
    rw [hnormSum]
    exact div_le_div_of_nonneg_right
      (ons_mvSeriesEvalNorm_pow_le hf n)
      (Nat.cast_nonneg n.factorial)
  refine ⟨?_, fun m ↦ ?_⟩
  · rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨hfixed, houter⟩
  rw [PowerSeries.coeff_subst hsubst]
  have hfinite :=
    PowerSeries.coeff_subst_finite hsubst (PowerSeries.exp ℂ) m
  have htf :
      (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.exp ℂ) •
        MvPowerSeries.coeff m (f ^ n)) =
      ∑ᶠ n : ℕ, PowerSeries.coeff n (PowerSeries.exp ℂ) •
        MvPowerSeries.coeff m (f ^ n) :=
    tsum_eq_finsum hfinite
  rw [← htf, ← tsum_mul_right]
  apply tsum_congr
  intro n
  rw [ons_powerSeries_exp_coeff_complex]
  simp only [smul_eq_mul]
  ring

lemma ons_MvSeriesEvalSummable_subst_exp
    {E : Type*} [DecidableEq E]
    (f : MvPowerSeries E ℂ) (weight : E → ℂ)
    (hsubst : PowerSeries.HasSubst f)
    (hf : ons_MvSeriesEvalSummable f weight) :
    ons_MvSeriesEvalSummable
      (PowerSeries.subst f (PowerSeries.exp ℂ)) weight := by
  obtain ⟨hnormJoint, hexpand⟩ := ons_subst_exp_expansion f weight hsubst hf
  have hnormJointSwap := (Equiv.prodComm (E →₀ ℕ) ℕ).summable_iff.mpr hnormJoint
  apply Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
    hnormJointSwap.prod
  rw [hexpand m]
  exact norm_tsum_le_tsum_norm (hnormJointSwap.prod_factor m)

lemma ons_mvSeriesEval_subst_exp
    {E : Type*} [DecidableEq E]
    (f : MvPowerSeries E ℂ) (weight : E → ℂ)
    (hsubst : PowerSeries.HasSubst f)
    (hf : ons_MvSeriesEvalSummable f weight) :
    ons_mvSeriesEval (PowerSeries.subst f (PowerSeries.exp ℂ)) weight =
      Complex.exp (ons_mvSeriesEval f weight) := by
  let H := fun n : ℕ ↦ fun m : E →₀ ℕ ↦
    (MvPowerSeries.coeff m (f ^ n) * ons_mvMonomialValue weight m) /
      (n.factorial : ℂ)
  obtain ⟨hnormJoint, hexpand⟩ := ons_subst_exp_expansion f weight hsubst hf
  have hjoint : Summable (Function.uncurry H) :=
    Summable.of_norm hnormJoint
  rw [ons_mvSeriesEval_eq]
  calc
    (∑' m : E →₀ ℕ,
        MvPowerSeries.coeff m
            (PowerSeries.subst f (PowerSeries.exp ℂ)) *
          ons_mvMonomialValue weight m) =
        ∑' m, ∑' n, H n m := tsum_congr hexpand
    _ = ∑' n, ∑' m, H n m := hjoint.tsum_comm
    _ = ∑' n : ℕ,
        ons_mvSeriesEval f weight ^ n / (n.factorial : ℂ) := by
      apply tsum_congr
      intro n
      calc
        (∑' m, H n m) =
            (∑' m : E →₀ ℕ,
              MvPowerSeries.coeff m (f ^ n) *
                ons_mvMonomialValue weight m) /
              (n.factorial : ℂ) := by
                simp only [H]
                rw [tsum_div_const]
        _ = ons_mvSeriesEval (f ^ n) weight / (n.factorial : ℂ) := rfl
        _ = ons_mvSeriesEval f weight ^ n / (n.factorial : ℂ) := by
          rw [ons_mvSeriesEval_pow hf]
    _ = Complex.exp (ons_mvSeriesEval f weight) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp
        (ons_mvSeriesEval f weight)).tsum_eq

end StatMech.Onsager
