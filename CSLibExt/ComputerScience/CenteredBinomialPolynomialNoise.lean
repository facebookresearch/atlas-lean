/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Lattice.CenteredBinomial
public import Mathlib.Probability.HasLaw

import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Basic.NNReal.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Union bound for centered-binomial polynomial noise

On a probability space, the independent integer coefficients of `k` polynomials with `n`
coefficients each, all with law `centeredBinomial η`, reduce modulo `q` without wraparound
when `2η < q`.
This module proves `centeredBinomial_polynomial_noise_tail`: for every real `t ≥ 0`, the
probability that some centered coefficient strictly exceeds `t` in absolute value is at most
`kn` times the single-coefficient tail, which is at most `2kn exp(-t²/η)`; almost surely, all
centered lifts equal the sampled integers and all their absolute values are at most `η`. The
centered representative uses the interval `(-q/2, q/2]`. The proof computes the
moment-generating function of the centered binomial law in closed form (binomial theorem
and `Real.cosh_le_exp_half_sq`), giving sub-Gaussian parameter `η / 2`; it bounds each
one-sided tail with the sub-Gaussian Chernoff bound, then applies the union bound over the
`kn` coefficients.

## References

* Roberto Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications And Supporting
  Documentation (version 3.02)*, 4 August 2021, §1.1, “Modular reductions” (p. 4) and
  “Sampling from a binomial distribution,” Algorithm 2 (p. 7).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.PublicKey.Lattice

/-- Positive naturals cast to positive reals. -/
private lemma pos_coe_of_pnat (η : ℕ+) : (0 : ℝ) < (η : ℝ) := by
  exact_mod_cast η.pos

/-- The centered binomial measure is the `2η`-trial fair binomial measure pushed forward
along the shift `k ↦ k - η`. This restates `centeredBinomial_eq_map_binomial` for measures. -/
private lemma toMeasure_centeredBinomial (η : ℕ+) :
    (centeredBinomial η).toMeasure =
      Bin(2 * (η : ℕ), ⟨1 / 2, by norm_num⟩).map fun k : ℕ => (k : ℤ) - η := by
  have h := congrArg PMF.toMeasure (centeredBinomial_eq_map_binomial η)
  rwa [← PMF.toMeasure_map _ _ Measurable.of_discrete, Measure.toPMF_toMeasure] at h

/-- Exponential moments of the integer cast are integrable against the centered binomial
measure, since it is the pushforward of a binomial measure. -/
private lemma integrable_exp_cast_centeredBinomial (η : ℕ+) (t : ℝ) :
    Integrable (fun z : ℤ => Real.exp (t * (z : ℝ))) (centeredBinomial η).toMeasure := by
  rw [toMeasure_centeredBinomial η]
  exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable).mpr (integrable_binomial _)

/-- Moment-generating-function bound for the centered binomial law: the real cast has
sub-Gaussian parameter `η / 2`. The integral over the shifted binomial measure is a finite
sum; the binomial theorem turns it into `((1 + e^t) / 2 · e^{-t/2})^{2η}`, and the `cosh`
bound `Real.cosh_le_exp_half_sq` gives `exp (η t² / 4)`. -/
private lemma mgf_cast_centeredBinomial_le (η : ℕ+) (t : ℝ) :
    mgf (fun z : ℤ => (z : ℝ)) (centeredBinomial η).toMeasure t ≤
      Real.exp (((η : ℝ) / 2) * t ^ 2 / 2) := by
  have hφ : AEMeasurable (fun k : ℕ => (k : ℤ) - η)
      Bin(2 * (η : ℕ), ⟨1 / 2, by norm_num⟩) := Measurable.of_discrete.aemeasurable
  have hfm : AEStronglyMeasurable (fun z : ℤ => Real.exp (t * (z : ℝ)))
      ((Bin(2 * (η : ℕ), ⟨1 / 2, by norm_num⟩)).map fun k : ℕ => (k : ℤ) - η) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [toMeasure_centeredBinomial η]
  change (∫ z, Real.exp (t * (z : ℝ)) ∂Bin(2 * (η : ℕ), ⟨1 / 2, by norm_num⟩).map
      (fun k : ℕ => (k : ℤ) - η)) ≤ Real.exp (((η : ℝ) / 2) * t ^ 2 / 2)
  rw [integral_map hφ hfm, integral_binomial]
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [h1]
  rw [← Nat.range_succ_eq_Iic]
  have hterm : ∀ k ∈ Finset.range (2 * (η : ℕ) + 1),
      ((2 * (η : ℕ)).choose k * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 * (η : ℕ) - k)) •
        Real.exp (t * ((((k : ℤ) - η : ℤ)) : ℝ))
      = Real.exp (-t * (η : ℝ)) * (1 / 2 : ℝ) ^ (2 * (η : ℕ)) *
        ((Real.exp t) ^ k * 1 ^ (2 * (η : ℕ) - k) * ((2 * (η : ℕ)).choose k : ℝ)) := by
    intro k hk
    have hkle : k ≤ 2 * (η : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((((k : ℤ) - η : ℤ)) : ℝ) = (k : ℝ) - (η : ℝ) := by simp
    have hexp1 : Real.exp (t * ((((k : ℤ) - η : ℤ)) : ℝ))
        = Real.exp (-t * (η : ℝ)) * (Real.exp t) ^ k := by
      rw [hcast]
      have harg : t * ((k : ℝ) - (η : ℝ)) = (-t * (η : ℝ)) + (k : ℝ) * t := by ring
      rw [harg, Real.exp_add, Real.exp_nat_mul]
    have hexp2 : ((2 * (η : ℕ)).choose k : ℝ) * (1 / 2 : ℝ) ^ k *
          (1 / 2 : ℝ) ^ (2 * (η : ℕ) - k)
        = ((2 * (η : ℕ)).choose k : ℝ) * (1 / 2 : ℝ) ^ (2 * (η : ℕ)) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkle]
    rw [smul_eq_mul, hexp1, hexp2, one_pow]
    ring
  have hcomm : Commute (Real.exp t) (1 : ℝ) := by
    change Real.exp t * 1 = 1 * Real.exp t
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, (Commute.add_pow hcomm _).symm]
  have hpow : Real.exp (-t * (η : ℝ)) * (1 / 2 : ℝ) ^ (2 * (η : ℕ)) *
        (Real.exp t + 1) ^ (2 * (η : ℕ))
      = (((Real.exp t + 1) / 2) * Real.exp (-t / 2)) ^ (2 * (η : ℕ)) := by
    have he2 : (Real.exp (-t / 2)) ^ (2 * (η : ℕ)) = Real.exp (-t * (η : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, div_pow (Real.exp t + 1) 2 (2 * (η : ℕ)), he2,
      div_pow (1 : ℝ) 2 (2 * (η : ℕ)), one_pow]
    ring
  rw [hpow]
  have hA_nonneg : (0 : ℝ) ≤ ((Real.exp t + 1) / 2) * Real.exp (-t / 2) := by positivity
  have hA_le : ((Real.exp t + 1) / 2) * Real.exp (-t / 2) ≤ Real.exp ((t / 2) ^ 2 / 2) := by
    have hcosh : ((Real.exp t + 1) / 2) * Real.exp (-t / 2) = Real.cosh (t / 2) := by
      have he : Real.exp t * Real.exp (-t / 2) = Real.exp (t / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hneg : (-(t / 2) : ℝ) = -t / 2 := by ring
      rw [Real.cosh_eq, hneg]
      linear_combination he / 2
    rw [hcosh]
    exact Real.cosh_le_exp_half_sq (t / 2)
  calc (((Real.exp t + 1) / 2) * Real.exp (-t / 2)) ^ (2 * (η : ℕ))
      ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ (2 * (η : ℕ)) := pow_le_pow_left₀ hA_nonneg hA_le _
    _ = Real.exp (((η : ℝ) / 2) * t ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring

/-- The real cast is sub-Gaussian with parameter `η / 2` under the centered binomial law. -/
private lemma hasSubgaussianMGF_cast_centeredBinomial (η : ℕ+) :
    HasSubgaussianMGF (fun z : ℤ => (z : ℝ))
      ⟨(η : ℝ) / 2, div_nonneg (le_of_lt (pos_coe_of_pnat η)) (by norm_num)⟩
      (centeredBinomial η).toMeasure :=
  ⟨integrable_exp_cast_centeredBinomial η, mgf_cast_centeredBinomial_le η⟩

/-- Single-coefficient tail bound: for `t ≥ 0`, the centered binomial tail past `t` (the
mass of `{z | t < |z|}`) is at most `2 exp(-t²/η)`. Both one-sided tails are bounded by
the sub-Gaussian Chernoff bound. -/
private lemma tail_centeredBinomial_le (η : ℕ+) (t : ℝ) (h_t : 0 ≤ t) :
    (centeredBinomial η).toMeasure {z : ℤ | t < |(z : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (η : ℝ))) := by
  have hpos : (0 : ℝ) ≤ (η : ℝ) / 2 :=
    div_nonneg (le_of_lt (pos_coe_of_pnat η)) (by norm_num)
  have hsg : HasSubgaussianMGF (fun z : ℤ => (z : ℝ)) ⟨(η : ℝ) / 2, hpos⟩
      (centeredBinomial η).toMeasure :=
    hasSubgaussianMGF_cast_centeredBinomial η
  have h1 := hsg.measure_ge_le (ε := t) h_t
  have h2 := hsg.neg.measure_ge_le (ε := t) h_t
  have h2' : ((centeredBinomial η).toMeasure).real {z : ℤ | t ≤ -((z : ℝ))}
      ≤ Real.exp (-t ^ 2 / (2 * NNReal.toReal ⟨(η : ℝ) / 2, hpos⟩)) := h2
  have h2c : (2 : ℝ) * NNReal.toReal ⟨(η : ℝ) / 2, hpos⟩ = (η : ℝ) := by
    change 2 * ((η : ℝ) / 2) = (η : ℝ)
    ring
  have hE : -(t ^ 2) / (2 * NNReal.toReal ⟨(η : ℝ) / 2, hpos⟩) = -(t ^ 2) / (η : ℝ) := by
    rw [h2c]
  have hsub : {z : ℤ | t < |(z : ℝ)|}
      ⊆ {z : ℤ | t ≤ (z : ℝ)} ∪ {z : ℤ | t ≤ -((z : ℝ))} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
    by_cases hr : 0 ≤ (z : ℝ)
    · rw [abs_of_nonneg hr] at hz
      exact Or.inl (le_of_lt hz)
    · rw [abs_of_neg (lt_of_not_ge hr)] at hz
      exact Or.inr (le_of_lt hz)
  have hreal : ((centeredBinomial η).toMeasure {z : ℤ | t < |(z : ℝ)|}).toReal
      ≤ 2 * Real.exp (-(t ^ 2) / (η : ℝ)) := by
    have hle := (measureReal_mono hsub
      (measure_ne_top (centeredBinomial η).toMeasure _)).trans
      (measureReal_union_le _ _)
    rw [hE] at h1 h2'
    calc ((centeredBinomial η).toMeasure {z : ℤ | t < |(z : ℝ)|}).toReal
        ≤ ((centeredBinomial η).toMeasure).real {z : ℤ | t ≤ (z : ℝ)} +
          ((centeredBinomial η).toMeasure).real {z : ℤ | t ≤ -((z : ℝ))} := hle
      _ ≤ Real.exp (-(t ^ 2) / (η : ℝ)) + Real.exp (-(t ^ 2) / (η : ℝ)) :=
        add_le_add h1 h2'
      _ = 2 * Real.exp (-(t ^ 2) / (η : ℝ)) := (two_mul _).symm
  have hfin : (centeredBinomial η).toMeasure {z : ℤ | t < |(z : ℝ)|} ≠ ∞ :=
    measure_ne_top _ _
  have hle_ofReal := ENNReal.ofReal_le_ofReal hreal
  rwa [ENNReal.ofReal_toReal hfin] at hle_ofReal

/-- The centered binomial measure is supported on its support: almost every draw lies in
`support_centeredBinomial`, since points outside the support have zero mass. -/
private lemma ae_mem_support_toMeasure (η : ℕ+) :
    ∀ᵐ z ∂(centeredBinomial η).toMeasure, z ∈ (centeredBinomial η).support :=
  mem_ae_iff.mpr ((PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete).mpr
    disjoint_compl_right)

/-- Each coefficient almost surely lies in the support of the centered binomial law. -/
private lemma ae_mem_support_coeff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (η : ℕ+)
    (X : Ω → ℤ) (hX : HasLaw X (centeredBinomial η).toMeasure P) :
    ∀ᵐ ω ∂P, X ω ∈ (centeredBinomial η).support := by
  have hμ : ∀ᵐ y ∂(P.map X), y ∈ (centeredBinomial η).support := by
    rw [hX.map_eq]
    exact ae_mem_support_toMeasure η
  exact (ae_map_iff hX.aemeasurable MeasurableSet.of_discrete).mp hμ

/-- **Union bound for centered-binomial polynomial noise.** On a probability space, let `X`
be the independent integer coefficients of `k` polynomials with `n` coefficients each, all
with law `centeredBinomial η`, where `η` is positive. Let `x` be their reductions modulo `q`.
If `2η < q`, then for every real `t ≥ 0`, the probability that some centered coefficient
strictly exceeds `t` in absolute value is at most `kn` times the single-coefficient tail,
which is at most `2kn exp(-t²/η)`. Almost surely, all centered lifts equal the original
sampled integers and all their absolute values are at most `η`; the latter is the
coefficient sup-norm bound. The centered representative uses the interval `(-q/2, q/2]`.
The finite coefficient-array formulation also allows an empty array. `HasLaw` supplies the
almost-everywhere measurability of each coefficient.

This is the union bound and Hoeffding consequence of the centered-binomial sampler in
Roberto Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications And Supporting
Documentation (version 3.02)*, 4 August 2021, §1.1, “Modular reductions” (p. 4) and
“Sampling from a binomial distribution,” Algorithm 2 (p. 7). -/
public theorem centeredBinomial_polynomial_noise_tail {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (η : ℕ+)
    {k n q : ℕ} (X : Ω → Fin k → Fin n → ℤ)
    (h_indep : iIndepFun (fun ij : Fin k × Fin n => fun ω => X ω ij.1 ij.2) P)
    (h_law : ∀ (i : Fin k) (j : Fin n),
      HasLaw (fun ω => X ω i j) (centeredBinomial η).toMeasure P)
    (h_noWrap : 2 * (η : ℕ) < q) (t : ℝ) (h_t : 0 ≤ t) :
    let x : Ω → Fin k → Fin n → ZMod q := fun ω i j => (X ω i j : ZMod q)
    let tail : ℝ≥0∞ := (centeredBinomial η).toMeasure {z : ℤ | t < |(z : ℝ)|}
    (P {ω | ∃ (i : Fin k) (j : Fin n), t < |((x ω i j).valMinAbs : ℝ)|} ≤
      (k : ℝ≥0∞) * (n : ℝ≥0∞) * tail) ∧
    ((k : ℝ≥0∞) * (n : ℝ≥0∞) * tail ≤
      ENNReal.ofReal (2 * (k : ℝ) * (n : ℝ) * Real.exp (-(t ^ 2) / (η : ℝ)))) ∧
    (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin n), (x ω i j).valMinAbs = X ω i j) ∧
    (∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin n), |((x ω i j).valMinAbs : ℝ)| ≤ (η : ℝ))
    := by
  have _ := h_indep
  intro x tail
  have h_ae_one : ∀ (i : Fin k) (j : Fin n),
      ∀ᵐ ω ∂P, X ω i j ∈ (centeredBinomial η).support :=
    fun i j => ae_mem_support_coeff P η _ (h_law i j)
  have h_all : ∀ᵐ ω ∂P, ∀ ij : Fin k × Fin n,
      X ω ij.1 ij.2 ∈ (centeredBinomial η).support :=
    ae_all_iff.mpr (fun ij => h_ae_one ij.1 ij.2)
  have h_ae_eq : ∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin n),
      (x ω i j).valMinAbs = X ω i j := by
    filter_upwards [h_all] with ω hω
    intro i j
    exact valMinAbs_intCast_of_mem_centeredBinomial_support h_noWrap (hω (i, j))
  refine ⟨?_, ?_, h_ae_eq, ?_⟩
  · have hIff : ∀ᵐ ω ∂P, (∃ (i : Fin k) (j : Fin n), t < |((x ω i j).valMinAbs : ℝ)|)
        ↔ (∃ (i : Fin k) (j : Fin n), t < |((X ω i j : ℝ))|) := by
      filter_upwards [h_ae_eq] with ω hω
      constructor
      · rintro ⟨i, j, h⟩
        exact ⟨i, j, by rw [hω i j] at h; exact h⟩
      · rintro ⟨i, j, h⟩
        exact ⟨i, j, by rw [← hω i j] at h; exact h⟩
    have hEq : {ω | ∃ (i : Fin k) (j : Fin n), t < |((x ω i j).valMinAbs : ℝ)|}
        =ᵐ[P] {ω | ∃ (i : Fin k) (j : Fin n), t < |((X ω i j : ℝ))|} := by
      filter_upwards [hIff] with ω h
      exact h
    have hUnion : {ω | ∃ (i : Fin k) (j : Fin n), t < |((X ω i j : ℝ))|}
        = ⋃ ij : Fin k × Fin n, {ω | t < |((X ω ij.1 ij.2 : ℝ))|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨i, j, h⟩
        exact ⟨(i, j), h⟩
      · rintro ⟨⟨i, j⟩, h⟩
        exact ⟨i, j, h⟩
    have hp_meas : MeasurableSet {z : ℤ | t < |(z : ℝ)|} := MeasurableSet.of_discrete
    have hterm : ∀ ij : Fin k × Fin n,
        P {ω | t < |((X ω ij.1 ij.2 : ℝ))|} = tail :=
      fun ij => HasLaw.measure_eq (h_law ij.1 ij.2) hp_meas
    calc P {ω | ∃ (i : Fin k) (j : Fin n), t < |((x ω i j).valMinAbs : ℝ)|}
        = P {ω | ∃ (i : Fin k) (j : Fin n), t < |((X ω i j : ℝ))|} :=
          measure_congr hEq
      _ = P (⋃ ij : Fin k × Fin n, {ω | t < |((X ω ij.1 ij.2 : ℝ))|}) := by
          rw [hUnion]
      _ ≤ ∑' ij : Fin k × Fin n, P {ω | t < |((X ω ij.1 ij.2 : ℝ))|} :=
          measure_iUnion_le _
      _ = (k : ℝ≥0∞) * (n : ℝ≥0∞) * tail := by
          rw [tsum_fintype]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  · have hsingle := tail_centeredBinomial_le η t h_t
    have h1k : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have h1kn : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by positivity
    have e1 : ((k : ℝ≥0∞)) = ENNReal.ofReal (k : ℝ) := (ENNReal.ofReal_natCast k).symm
    have e2 : ((n : ℝ≥0∞)) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    calc (k : ℝ≥0∞) * (n : ℝ≥0∞) * tail
        ≤ (k : ℝ≥0∞) * (n : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.exp (-(t ^ 2) / (η : ℝ))) := mul_le_mul_right hsingle _
      _ = ENNReal.ofReal (2 * (k : ℝ) * (n : ℝ) * Real.exp (-(t ^ 2) / (η : ℝ))) := by
          rw [e1, e2, ← ENNReal.ofReal_mul h1k, ← ENNReal.ofReal_mul h1kn]
          congr 1
          ring
  · filter_upwards [h_all] with ω hω
    intro i j
    have hz : X ω i j ∈ (centeredBinomial η).support := hω (i, j)
    have hval : (x ω i j).valMinAbs = X ω i j :=
      valMinAbs_intCast_of_mem_centeredBinomial_support h_noWrap (hω (i, j))
    rw [support_centeredBinomial η] at hz
    rw [Set.mem_Icc] at hz
    rw [hval]
    have h1 : (-(η : ℝ)) ≤ ((X ω i j : ℝ)) := by exact_mod_cast hz.1
    have h2 : (((X ω i j : ℝ))) ≤ (η : ℝ) := by exact_mod_cast hz.2
    rw [abs_le]
    constructor <;> linarith

end Cslib.Crypto.PublicKey.Lattice
