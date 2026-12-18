/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Classical.GeneticVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Controlling the small-effect approximation in pure pleiotropy

For a mutation with log-fitness cost `x > 0`, the selection coefficient is `s = 1 - exp(-x)`.
Replacing `x / s` by one in the mutation input loses a strictly positive term whenever
the trait effect is nonzero. A uniform bound on the cost gives a linear error factor.
-/

namespace Domains.Biology.SelectionSurrogate

open MeasureTheory Filter Real WantedExt.Biology.GeneticVarianceWanted

variable {m : Measure (ℝ × ℝ)} {ν : ℝ}

private theorem coefficient {p : ℝ × ℝ} (hx : 0 < p.1) :
    0 < selectionCoefficient p ∧ selectionCoefficient p < p.1 ∧
      p.1 ≤ (1 + p.1) * selectionCoefficient p := by
  unfold selectionCoefficient
  have hu := Real.add_one_le_exp p.1
  have hv := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-p.1)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hv
  refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)), ?_, ?_⟩
  · linarith only [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]
  · linarith only [hv]

private theorem pointwise {p : ℝ × ℝ} (hx : 0 < p.1) :
    p.2 ^ 2 ≤ p.1 * p.2 ^ 2 / selectionCoefficient p ∧
    p.1 * p.2 ^ 2 / selectionCoefficient p ≤ (1 + p.1) * p.2 ^ 2 := by
  obtain ⟨hs, hlt, hle⟩ := coefficient hx
  constructor
  · rw [le_div_iff₀ hs, mul_comm]
    exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
  · rw [div_le_iff₀ hs, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private theorem integrable_sq (hx : ∀ᵐ p ∂m, 0 < p.1)
    (hi : Integrable (fun p => p.1 * p.2 ^ 2 / selectionCoefficient p) m) :
    Integrable (fun p => p.2 ^ 2) m := by
  refine hi.mono' (measurable_snd.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hx] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pointwise hp).1

/-- **Strict error in the mutation-input surrogate.** For a measure on mutation effects
`(x,z)` with positive log-fitness cost almost everywhere, let `s = 1 - exp(-x)` and `ν > 0`.
If `2ν ∫ x z² / s` is positive, then `0 < s < x` almost everywhere and the surrogate
`2ν ∫ z²` is positive and strictly smaller than the exact input. No symmetry or stationary
law is needed. Derived here by identifying where the pointwise comparison is strict. -/
public theorem strict_surrogate (hν : 0 < ν) (hx : ∀ᵐ p ∂m, 0 < p.1)
    (h : 0 < 2 * ν * ∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m) :
    (∀ᵐ p ∂m, 0 < selectionCoefficient p ∧ selectionCoefficient p < p.1) ∧
    0 < 2 * ν * (∫ p, p.2 ^ 2 ∂m) ∧
    2 * ν * (∫ p, p.2 ^ 2 ∂m) < 2 * ν * ∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m := by
  let f (p : ℝ × ℝ) := p.1 * p.2 ^ 2 / selectionCoefficient p
  let g (p : ℝ × ℝ) := p.2 ^ 2
  have hn : 0 < 2 * ν := by positivity
  have hf : 0 < ∫ p, f p ∂m := pos_of_mul_pos_right h hn.le
  have hi : Integrable f m := by
    by_contra hbad
    exact hf.ne' (integral_undef hbad)
  have hj : Integrable g m := integrable_sq hx hi
  have hne : ¬ g =ᵐ[m] 0 := by
    intro he
    have hz : f =ᵐ[m] 0 := by
      filter_upwards [he] with p hp
      change p.2 ^ 2 = 0 at hp
      simp [f, hp]
    exact hf.ne' (by rw [integral_congr_ae hz]; simp)
  have hg : 0 ≤ᵐ[m] g := Eventually.of_forall fun p => sq_nonneg p.2
  refine ⟨hx.mono fun _ hp => ⟨(coefficient hp).1, (coefficient hp).2.1⟩,
    mul_pos hn (lt_of_le_of_ne (integral_nonneg_of_ae hg)
      (Ne.symm (mt (integral_eq_zero_iff_of_nonneg_ae hg hj).mp hne))), ?_⟩
  apply mul_lt_mul_of_pos_left _ hn
  have hfg : g ≤ᵐ[m] f := hx.mono fun _ hp => (pointwise hp).1
  refine lt_of_le_of_ne (integral_mono_ae hj hi hfg) ?_
  intro he
  have hz : (fun p => f p - g p) =ᵐ[m] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae (hfg.mono fun _ hp => sub_nonneg.mpr hp)
      (show Integrable (fun p => f p - g p) m from hi.sub hj)).mp
    rw [integral_sub hi hj, he, sub_self]
  apply hne
  filter_upwards [hx, hz] with p hp heq
  change p.2 ^ 2 = 0
  by_contra hpos
  have hlt : g p < f p := by
    change p.2 ^ 2 < p.1 * p.2 ^ 2 / selectionCoefficient p
    rw [lt_div_iff₀ (coefficient hp).1, mul_comm]
    exact mul_lt_mul_of_pos_right (coefficient hp).2.1
      (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hpos))
  exact hlt.ne' (sub_eq_zero.mp heq)

/-- **Linear error factor.** On a measure of mutation effects with `0 < x ≤ δ` almost
everywhere and integrable `x z² / (1 - exp(-x))`, the exact input at nonnegative rate `ν`
is at most `1 + δ` times the surrogate `2ν ∫ z²`, hence at most `exp δ` times it.
Derived here using `x ≤ (1+x)(1-exp(-x))`. -/
public theorem surrogate_upper (hν : 0 ≤ ν) (hx : ∀ᵐ p ∂m, 0 < p.1)
    (hi : Integrable (fun p => p.1 * p.2 ^ 2 / selectionCoefficient p) m)
    {δ : ℝ} (hd : ∀ᵐ p ∂m, p.1 ≤ δ) :
    2 * ν * (∫ p, p.1 * p.2 ^ 2 / selectionCoefficient p ∂m) ≤
      (1 + δ) * (2 * ν * ∫ p, p.2 ^ 2 ∂m) ∧
    (1 + δ) * (2 * ν * ∫ p, p.2 ^ 2 ∂m) ≤ exp δ * (2 * ν * ∫ p, p.2 ^ 2 ∂m) := by
  constructor
  · rw [mul_left_comm (1 + δ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono_ae hi ((integrable_sq hx hi).const_mul _) ?_
    filter_upwards [hx, hd] with p hp hδ
    exact (pointwise hp).2.trans (mul_le_mul_of_nonneg_right (add_le_add_right hδ 1) (sq_nonneg _))
  · have hsq : 0 ≤ ∫ p, p.2 ^ 2 ∂m := integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact add_one_le_exp δ) (by positivity)

/-- **Dominance bound.** If `z = d a` almost everywhere with `0 ≤ d ≤ 1` and `a²` integrable,
the surrogate `2ν ∫ z²` is at most four times the mutational variance `(ν/2) ∫ a²` for `ν ≥ 0`.
Derived here by squaring the dominance relation. -/
public theorem dominance_bound (hν : 0 ≤ ν) {a d : ℝ × ℝ → ℝ}
    (hi : Integrable (fun p => a p ^ 2) m)
    (hd : ∀ᵐ p ∂m, 0 ≤ d p ∧ d p ≤ 1 ∧ p.2 = d p * a p) :
    2 * ν * (∫ p, p.2 ^ 2 ∂m) ≤ 4 * (ν / 2 * ∫ p, a p ^ 2 ∂m) := by
  have he : (fun p => p.2 ^ 2) ≤ᵐ[m] (fun p => a p ^ 2) := by
    filter_upwards [hd] with p hp
    rw [hp.2.2, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (by simpa using (sq_le_sq₀ hp.1 zero_le_one).mpr hp.2.1)
  have hj : Integrable (fun p => p.2 ^ 2) m := by
    refine hi.mono' (measurable_snd.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [he] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp
  rw [← mul_assoc, show 4 * (ν / 2) = 2 * ν by ring]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hj hi he) (by positivity)

end Domains.Biology.SelectionSurrogate
