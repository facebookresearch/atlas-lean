/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InformationTheory

private lemma intervalProb {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (cond (volume : Measure ℝ) (Icc 0 t)) := by
  apply cond_isProbabilityMeasure_of_finite
  · simpa only [Real.volume_Icc, sub_zero] using (ENNReal.ofReal_pos.mpr ht).ne'
  · simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true]

-- Identify the actual product probability, not just the mass of the small cube.
private lemma endpoint_cube_density (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : Fin n => cond (volume : Measure ℝ) (Icc 0 t)) =
      ENNReal.ofReal ((t⁻¹) ^ n) •
        (volume : Measure (Fin n → ℝ)).restrict (univ.pi fun _ => Icc 0 t) := by
  let _ := intervalProb ht
  apply Measure.pi_eq
  intro S hS
  simp only [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.univ_pi hS), ← Set.pi_inter_distrib,
    volume_pi_pi, Measure.restrict_apply (hS _), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_pow (inv_nonneg.mpr ht.le), ENNReal.ofReal_inv_of_pos ht]

open Classical in
/-- **Exact two-endpoint risk for estimating the upper limit of a uniform law.**

Let $n$ be any natural number, zero included, and $0<a<b$. For $t\in\{a,b\}$, the
sample $x\in\mathbb R^n$ has $n$ independent coordinates, each uniform on $[0,t]$. An
estimator is a deterministic measurable map $F:\mathbb R^n\to\mathbb R$, and its risk
$R_t(F)\in[0,\infty]$ at $t$ is the extended expected squared loss
$\mathbb E_t[(F(x)-t)^2]$. Write $s=\sqrt{(a/b)^n}$ and let $T$ report $(a+sb)/(1+s)$ on
the cube $[0,a]^n$ and $b$ outside it. Then $T$ is measurable,
$R_a(T)=R_b(T)=(s(b-a)/(1+s))^2$, and every measurable $F$ satisfies
$\max(R_a(F),R_b(F))\ge(s(b-a)/(1+s))^2$; the worst risk here is this maximum over the
two endpoints only. For $n=0$ the sample space is a single point, $s=1$, $T$ is the
constant $(a+b)/2$, and both risks equal $(b-a)^2/4$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024, §31.1, Example 31.2, p. 596,
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. The example
uses two uniform endpoints to obtain a squared-risk lower bound of order
$n^{-2}$. The exact two-endpoint value and equalizing estimator are derived here. -/
theorem two_endpoint_uniform_minimax (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let U := fun t : ℝ =>
      Measure.pi fun _ : Fin n => cond (volume : Measure ℝ) (Icc 0 t)
    let A : Set (Fin n → ℝ) := univ.pi fun _ => Icc 0 a
    let s := Real.sqrt ((a / b) ^ n)
    let m := (a + s * b) / (1 + s)
    let V := (s * (b - a) / (1 + s)) ^ 2
    let T := fun x : Fin n → ℝ => if x ∈ A then m else b
    let R := fun t (F : (Fin n → ℝ) → ℝ) =>
      ∫⁻ x, ENNReal.ofReal ((F x - t) ^ 2) ∂U t
    Measurable T ∧ R a T = ENNReal.ofReal V ∧ R b T = ENNReal.ofReal V ∧
      ∀ F, Measurable F → ENNReal.ofReal V ≤ max (R a F) (R b F) := by
  classical
  intro U A s m V T R
  have hb := ha.trans hab
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have sub : A ⊆ univ.pi (fun _ : Fin n => Icc 0 b) := by
    intro x hx i hi
    exact ⟨(hx i hi).1, (hx i hi).2.trans hab.le⟩
  have hs : 0 < s := Real.sqrt_pos.2 (pow_pos (div_pos ha hb) _)
  have hs2 : s ^ 2 = (a / b) ^ n := Real.sq_sqrt (pow_nonneg (div_pos ha hb).le _)
  have hd : 1 + s ≠ 0 := by positivity
  have hV : 0 ≤ V := sq_nonneg _
  let _ := intervalProb ha
  have : IsProbabilityMeasure (U a) := by dsimp only [U]; infer_instance
  have self : (U a).restrict A = U a := by
    change (Measure.pi _).restrict A = Measure.pi _
    rw [endpoint_cube_density n ha, Measure.restrict_smul,
      Measure.restrict_restrict_of_subset (Subset.rfl : A ⊆ A)]
  have restriction : (U b).restrict A = ENNReal.ofReal (s ^ 2) • U a := by
    change (Measure.pi _).restrict A = _ • Measure.pi _
    rw [endpoint_cube_density n hb, endpoint_cube_density n ha,
      Measure.restrict_smul, Measure.restrict_restrict_of_subset sub, smul_smul,
      ← ENNReal.ofReal_mul (sq_nonneg s), hs2, ← mul_pow]
    have e : a / b * a⁻¹ = b⁻¹ := by field_simp [ha.ne', hb.ne']
    rw [e]
  have mass : U b A = ENNReal.ofReal (s ^ 2) := by
    have h := congrArg (fun μ : Measure (Fin n → ℝ) => μ univ) restriction
    simpa only [Measure.restrict_apply_univ, smul_apply, measure_univ,
      smul_eq_mul, mul_one] using h
  have inside : ∀ᵐ x ∂U a, x ∈ A := by
    simpa only [self] using (ae_restrict_mem (μ := U a) hA)
  have eqA : (m - a) ^ 2 = V := by
    dsimp only [m, V]
    field_simp [hd]; ring
  have eqB : (m - b) ^ 2 * s ^ 2 = V := by
    dsimp only [m, V]
    field_simp [hd]; ring
  refine ⟨Measurable.ite hA measurable_const measurable_const, ?_, ?_, ?_⟩
  · calc
      R a T = ∫⁻ _ : Fin n → ℝ, ENNReal.ofReal V ∂U a := by
        apply lintegral_congr_ae
        filter_upwards [inside] with x hx
        simp only [T, ite_eq_left hx, eqA]
      _ = _ := by simp
  · have ind :
        (fun x => ENNReal.ofReal ((T x - b) ^ 2)) =
          A.indicator (fun _ => ENNReal.ofReal ((m - b) ^ 2)) := by
        funext x
        by_cases hx : x ∈ A <;> simp [T, hx, Set.indicator]
    change (∫⁻ x, ENNReal.ofReal ((T x - b) ^ 2) ∂U b) = _
    rw [ind, lintegral_indicator_const hA, mass,
      ← ENNReal.ofReal_mul (sq_nonneg _), eqB]
  · intro F hF
    let f := fun x => ENNReal.ofReal ((F x - a) ^ 2)
    let g := fun x => ENNReal.ofReal ((F x - b) ^ 2)
    let w := ENNReal.ofReal s
    let c := ENNReal.ofReal (s ^ 2)
    let v := ENNReal.ofReal V
    have hf : Measurable f := ((hF.sub measurable_const).pow_const 2).ennreal_ofReal
    have hg : Measurable g := ((hF.sub measurable_const).pow_const 2).ennreal_ofReal
    have bound (z : ℝ) :
        (s + 1) * V ≤ s * (z - a) ^ 2 + s ^ 2 * (z - b) ^ 2 := by
      have gap : s * (z - a) ^ 2 + s ^ 2 * (z - b) ^ 2 - (s + 1) * V =
          s * (1 + s) * (z - m) ^ 2 := by
        dsimp only [V, m]
        field_simp [hd]; ring
      have hpos : 0 ≤ s * (1 + s) * (z - m) ^ 2 := by positivity
      linarith only [gap, hpos]
    have point (x : Fin n → ℝ) : (w + 1) * v ≤ w * f x + c * g x := by
      have h := ENNReal.ofReal_le_ofReal (bound (F x))
      simpa only [w, v, f, c, ENNReal.ofReal_add hs.le zero_le_one,
        ENNReal.ofReal_mul (show 0 ≤ s + 1 by linarith), ENNReal.ofReal_one,
        ENNReal.ofReal_add (mul_nonneg hs.le (sq_nonneg _))
          (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul (sq_nonneg s)] using h
    have dominated : c * (∫⁻ x, g x ∂U a) ≤ R b F := by
      calc
        _ = ∫⁻ x, g x ∂(c • U a) := by rw [lintegral_smul_measure]; rfl
        _ = ∫⁻ x in A, g x ∂U b := by rw [restriction]
        _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
    let M := max (R a F) (R b F)
    have weighted : (w + 1) * v ≤ (w + 1) * M := by
      calc
        _ = ∫⁻ _ : Fin n → ℝ, (w + 1) * v ∂U a := by simp
        _ ≤ ∫⁻ x, w * f x + c * g x ∂U a := lintegral_mono point
        _ = w * R a F + c * (∫⁻ x, g x ∂U a) := by
          have wf : Measurable (fun x => w * f x) := measurable_const.mul hf
          rw [lintegral_add_left wf,
            lintegral_const_mul w hf, lintegral_const_mul c hg]
        _ ≤ w * M + M := add_le_add
          (mul_le_mul_right (le_max_left (R a F) (R b F)) w)
          (dominated.trans (le_max_right _ _))
        _ = _ := by rw [add_mul, one_mul]
    exact (ENNReal.mul_le_mul_iff_right (by simp : w + 1 ≠ 0)
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)).1 weighted

end InformationTheory
