/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open MeasureTheory Set
open scoped ENNReal

/-- **An unidentified regression direction makes worst-case coefficient risk infinite.**
Let $L:E\to F$ be a real linear observation map from a real normed parameter space into a real
normed observation space with a measurable structure; use the Borel sets on $E$. Suppose $L$
annihilates a nonzero vector. Observe $L\theta+Z$, with $Z$ measurable on a probability space
and its law not depending on $\theta$. Every measurable estimator has unbounded worst-case
squared norm error for unrestricted $\theta\in E$. Risk uses the extended nonnegative
integral, so this also covers estimators whose second moment is infinite.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.3(a), (VI.1), p. 660, asks for unbounded coefficient
risk for a rank-deficient design with standard Gaussian noise. The normed-space result
for arbitrary parameter-independent additive noise and extended risks is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem nullspace_regression_risk {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : E →ₗ[ℝ] F) (v : E) (nv : v ≠ 0) (ker : L v = 0) (Z : Ω → F) (mz : Measurable Z)
    (T : F → E) (mt : Measurable T) :
    let risk := fun θ : E => ∫⁻ ω, ENNReal.ofReal (‖T (L θ + Z ω) - θ‖ ^ 2) ∂μ
    (⨆ θ : E, risk θ) = ⊤ := by
  intro risk
  by_contra small
  obtain ⟨n,hn⟩ := exists_nat_gt (⨆ θ : E,risk θ).toReal
  have bound : (⨆ θ : E,risk θ) ≤ (n:ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal small (by simp)).mp; simpa using hn.le
  have ub θ : risk θ ≤ (n:ℝ≥0∞) := (le_iSup risk θ).trans bound
  let t : ℝ := ((n:ℝ)+1)/‖v‖
  let z := t • v
  have t0 : 0<t := div_pos (by positivity) (norm_pos_iff.mpr nv)
  have zn : ‖z‖=(n:ℝ)+1 := by
    dsimp [z]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos t0]; dsimp [t]
    field_simp [(norm_ne_zero_iff.mpr nv)]
  have zero : L z = 0 := by simp [z,ker]
  let P := fun ω => ENNReal.ofReal (‖T (Z ω)-z‖^2)
  let Q := fun ω => ENNReal.ofReal (‖T (Z ω)+z‖^2)
  have p : (∫⁻ ω,P ω ∂μ) ≤ n := by simpa [risk,zero,P] using ub z
  have q : (∫⁻ ω,Q ω ∂μ) ≤ n := by simpa [risk,zero,Q] using ub (-z)
  have point ω : ENNReal.ofReal (2*‖z‖^2) ≤ P ω+Q ω := by
    let u := T (Z ω)
    have tri := norm_sub_le (u+z) (u-z)
    have eq : u+z-(u-z)= (2:ℝ) • z := by rw [two_smul]; abel
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at tri
    dsimp only [P,Q]; rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal; change 2*‖z‖^2 ≤ ‖u-z‖^2+‖u+z‖^2
    nlinarith [sq_nonneg (‖u+z‖-‖u-z‖),
      sq_le_sq₀ (by positivity : 0≤2*‖z‖) (by positivity : 0≤‖u+z‖+‖u-z‖) |>.mpr tri]
  have mP : Measurable P :=
    ENNReal.measurable_ofReal.comp (((mt.comp mz).sub_const z).norm.pow_const 2)
  have b := lintegral_mono (μ := μ) point
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_left mP Q] at b
  have e := b.trans (add_le_add p q); rw [zn] at e
  have r := ENNReal.toReal_mono (by finiteness) e
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*((n:ℝ)+1)^2),
    ENNReal.toReal_add (by simp) (by simp)] at r
  simp only [ENNReal.toReal_natCast] at r; nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]

end InformationTheory
