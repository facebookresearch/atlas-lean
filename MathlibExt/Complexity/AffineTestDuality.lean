/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Real MeasureTheory
open scoped ENNReal

/-- **Affine hypercontractivity passes to the conjugate norm.**
Let $X$ be a real random input on a probability space, in $L^q$ for $2\le q\le\infty$.
Write $p$ for the conjugate exponent, so $1\le p\le2$. Fix $0\le r\le1$. Suppose that,
for every real offset and slope, damping the slope by $r$ gives an $L^q$ norm at most
the original $L^2$ norm. Then damping by the same $r$ gives an $L^2$ norm at most the
original $L^p$ norm. No centering hypothesis on the input is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Proposition 10.8, p. 288. The proposition uses hypercontractivity with
multiplier below one. The formulation allowing multiplier one and not imposing centering
separately is proved here. -/
theorem affine_test_duality {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : p ≤ 2) (hq : 2 ≤ q)
    (X : Ω → ℝ) (mem : MemLp X q μ) (r : Set.Icc (0 : ℝ) 1) :
    let F := fun a b : ℝ => fun x => a+b*X x
    (∀ a b, lpNorm (F a ((r:ℝ)*b)) q μ ≤ lpNorm (F a b) 2 μ) →
      ∀ a b, lpNorm (F a ((r:ℝ)*b)) 2 μ ≤ lpNorm (F a b) p μ := by
  intro F hc a b
  let m := ∫ x,X x ∂μ; let v := ∫ x,X x^2 ∂μ
  have two := mem.mono_exponent hq
  have affine (c d : ℝ) : MemLp (F c d) q μ := (memLp_const _).add (mem.const_smul d)
  have cross (a b c d : ℝ) : (∫ x,F a b x*F c d x ∂μ)=a*c+(a*d+b*c)*m+(b*d)*v := by
    have id x : F a b x*F c d x = a*c+(a*d+b*c)*X x+(b*d)*X x^2 := by dsimp only [F]; ring
    have I : Integrable (fun x => a*c+(a*d+b*c)*X x) μ :=
      integrable_const_add_iff.mpr ((two.integrable one_le_two).const_mul _)
    simp_rw [id]; rw [integral_add I (two.integrable_sq.const_mul _),
      integral_add (integrable_const _) ((two.integrable one_le_two).const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul (b*d) (fun x => X x^2)]
    simp [m,v]
  have norm (c d : ℝ) : lpNorm (F c d) 2 μ^2=∫ x,F c d x*F c d x ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      (affine c d).aestronglyMeasurable]
    norm_num [← sqrt_eq_rpow, ← pow_two,Real.norm_eq_abs,sq_abs,
      integral_nonneg fun x => sq_nonneg (F c d x)]
  have mono (c d : ℝ) : lpNorm (F c d) 2 μ ≤ lpNorm (F c d) q μ :=
    ENNReal.toReal_mono (affine c d).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hq)
  have necc (c : ℝ) : 0 ≤ 2*c*((1-(r:ℝ))*m)+(1-(r:ℝ)^2)*v := by
    have H := (mono c ((r:ℝ)*1)).trans (hc c 1)
    have H' := (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).2 H
    rw [norm,norm,cross,cross] at H'; linarith only [H']
  have center : (1-(r:ℝ))*m=0 := by
    by_contra zz
    let t := (1-(r:ℝ))*m; let y := (1-(r:ℝ)^2)*v
    have H := necc (-(1+y)/(2*t))
    change 0≤2*(-(1+y)/(2*t))*t+y at H
    have Z : 2*(-(1+y)/(2*t))*t= -(1+y) := by
      have nt : t≠0 := zz
      field_simp
    rw [Z] at H; linarith
  let u := F a b; let z := F a ((r:ℝ)*((r:ℝ)*b)); let h := F a ((r:ℝ)*b)
  have U := (affine a b).mono_exponent (hp.trans hq); have Z := affine a ((r:ℝ)*((r:ℝ)*b))
  have M : MemLp (fun x => u x*z x) 1 μ := U.smul Z
  have hold : (∫ x,u x*z x ∂μ) ≤ lpNorm u p μ * lpNorm z q μ := by
    calc _ ≤ ∫ x,‖u x*z x‖ ∂μ := integral_mono (M.integrable le_rfl) (M.integrable le_rfl).norm
             (fun x => le_abs_self _)
         _ = lpNorm (u • z) 1 μ := (lpNorm_one_eq_integral_norm M.aestronglyMeasurable).symm
         _ ≤ _ := by
           rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
           exact ENNReal.toReal_mono (ENNReal.mul_ne_top U.eLpNorm_ne_top Z.eLpNorm_ne_top)
             (eLpNorm_smul_le_mul_eLpNorm U.aestronglyMeasurable Z.aestronglyMeasurable)
  have eq : lpNorm h 2 μ^2=∫ x,u x*z x ∂μ := by
    dsimp only [h,u,z]; rw [norm,cross,cross]; linear_combination a*b*((r:ℝ)-1)*center
  have H := hold.trans (mul_le_mul_of_nonneg_left (hc a ((r:ℝ)*b)) lpNorm_nonneg)
  change lpNorm h 2 μ≤lpNorm u p μ
  by_contra! neg; nlinarith only [eq,H,mul_pos (sub_pos.mpr neg) (lt_of_le_of_lt lpNorm_nonneg neg)]

end MathlibExt.Complexity
