/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Real Set
open scoped ENNReal

/-- **Signed randomization dominates a half-strength centered input.**
Let a real input on a probability space have zero mean and finite $q$-moment, for any
finite real $q\ge1$. After adding a real offset, its half-strength $q$-norm is no larger
than its $q$-norm when an independent fair sign multiplies the full input. The signed
moment averages the positive and negative cases with weight one half each.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Lemma 10.15, p. 290. -/
theorem random_sign_moment_comparison {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (q : ℝ) (hq : 1 ≤ q) (mem : MemLp X (ENNReal.ofReal q) μ)
    (zero : (∫ x, X x ∂μ) = 0) (a : ℝ) :
    (∫ x, |a+X x/2|^q ∂μ)^(1/q) ≤ ((∫ x,(|a+X x|^q+|a-X x|^q)/2 ∂μ))^(1/q) := by
  have qp := zero_lt_one.trans_le hq
  have one : (1:ℝ≥0∞)≤ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have moment (g : Ω → ℝ) (m : MemLp g (ENNReal.ofReal q) μ) : Integrable (fun x => |g x|^q) μ := by
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal qp.le] using m.integrable_norm_rpow'
  have plus : MemLp (fun x => a+X x) (ENNReal.ofReal q) μ := (memLp_const _).add mem
  have minus : MemLp (fun x => a-X x) (ENNReal.ofReal q) μ := (memLp_const _).sub mem
  have half : MemLp (fun x => a+X x/2) (ENNReal.ofReal q) μ := by
    simpa only [div_eq_inv_mul] using (show MemLp (fun x => a+(2:ℝ)⁻¹*X x) _ μ from
      (memLp_const _).add (mem.const_smul (2:ℝ)⁻¹))
  let φ := fun x : ℝ => |x|^q
  have convex : ConvexOn ℝ univ φ := by
    refine ⟨convex_univ,?_⟩; intro x _ y _ u v hu hv huv
    change |u*x+v*y|^q ≤ u*|x|^q+v*|y|^q
    have tri := abs_add_le (u*x) (v*y)
    rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv] at tri
    exact (rpow_le_rpow (abs_nonneg _) tri qp.le).trans
      ((convexOn_rpow hq).2 (abs_nonneg x) (abs_nonneg y) hu hv huv)
  have lower : φ a ≤ ∫ x,φ (a-X x) ∂μ := by
    have J := convex.map_integral_le (by dsimp [φ]; fun_prop) isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) (minus.integrable one) (moment _ minus)
    simpa [integral_sub (integrable_const _) (mem.integrable one),zero] using J
  have point x : φ (a+X x/2) ≤ (φ (a+X x)+φ a)/2 := by
    have J := convex.2 (mem_univ (a+X x)) (mem_univ a) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (0:ℝ)≤1/2) (by norm_num)
    convert J using 1 <;> simp only [smul_eq_mul] <;> congr 1 <;> ring
  apply rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _ (by positivity)
  have H := integral_mono (moment _ half)
    (((moment _ plus).add (integrable_const (φ a))).div_const 2) point
  rw [integral_div] at H; simp only [Pi.add_apply] at H
  rw [integral_add (moment _ plus) (integrable_const _),integral_const,probReal_univ,one_smul] at H
  rw [integral_div,integral_add (moment _ plus) (moment _ minus)]; linarith only [H,lower]

end MathlibExt.Complexity
