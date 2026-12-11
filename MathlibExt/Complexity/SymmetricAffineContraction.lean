/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BooleanCube
public import MathlibExt.Probability.Hypercontractivity.SmallSetExpansion
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real MeasureTheory Finset BooleanCube StatMech.Probability
open scoped BigOperators ENNReal

private lemma fair_affine (a b q : ℝ) (hq : 2 < q) :
    let r := (sqrt (q-1))⁻¹
    (|a+r*b|^q+|a-r*b|^q)/2 ≤ (a^2+b^2)^(q/2) := by
  intro r
  let F := fun z : BoolCube 1 => a+b*cubeVal (z 0)
  let e := Equiv.funUnique (Fin 1) Bool
  have avg (g : BoolCube 1 → ℝ) : (𝔼 z,g z)=(g (fun _ => true)+g (fun _ => false))/2 := by
    rw [expect_eq_sum_div_two_pow, ← e.symm.sum_comp g,Fintype.sum_bool]
    norm_num [e,Equiv.funUnique]
    congr 1
  have eval (z : BoolCube 1) : boolNoiseOp r F z = a+r*b*cubeVal (z 0) := by
    rw [boolNoiseOp, ← e.symm.sum_comp,Fintype.sum_bool]; cases h : z 0 <;>
      simp [e,Equiv.funUnique,F,h,cubeVal] <;> ring
  have H := hypercontractivity_theorem F (p := 2) (q := q) (ρ := r) (by norm_num) hq.le
    (inv_nonneg.mpr (sqrt_nonneg _)) (by norm_num [r,sqrt_div (by norm_num : (0:ℝ)≤2-1),one_div])
  have U := rpow_le_rpow (bnt_qnorm_nonneg _ _) H (by linarith : 0≤q)
  rw [bnt_qnorm_rpow_self (by linarith),bnt_qnormPow,bnt_uexp_eq_expect,avg] at U
  have V : bnt_qnorm 2 F^2=a^2+b^2 := by rw [bnt_qnorm_two_sq,avg]; dsimp [F,cubeVal]; ring
  have R : bnt_qnorm 2 F^q=(a^2+b^2)^(q/2) := by
    rw [← V, ← rpow_natCast_mul (bnt_qnorm_nonneg _ _)]; congr 1; push_cast; ring
  simpa only [eval,cubeVal,mul_one,mul_neg_one,sub_eq_add_neg,R] using U

/-- **Moment contraction for a symmetric real input.**
Let $X$ have a real probability law invariant under negation, with $\mathbb E X^2=1$.
For any finite real $q>2$ suppose its $q$-norm $C$ is finite. Put
$r=1/(C\sqrt{q-1})$. For all real offsets $a$ and slopes $b$, the probability $q$-norm
of $a+rbX$ is at most the quadratic norm of $a+bX$. The law need not be discrete.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 10.13, p. 289. -/
theorem symmetric_affine_contraction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (sym : MeasurePreserving (fun x : ℝ => -x) μ μ) (q : ℝ) (hq : 2 < q)
    (mem : MemLp (fun x : ℝ => x) (ENNReal.ofReal q) μ) (unit : (∫ x, x^2 ∂μ) = 1) :
    let C := lpNorm (fun x : ℝ => x) (ENNReal.ofReal q) μ
    let r := 1/(C*sqrt (q-1))
    ∀ a b : ℝ, lpNorm (fun x => a+r*b*x) (ENNReal.ofReal q) μ ≤ lpNorm (fun x => a+b*x) 2 μ := by
  intro C r a b
  have qp : 0<q := by linarith
  let Q := ENNReal.ofReal q; let h := ENNReal.ofReal (q/2)
  have two : MemLp (fun x : ℝ => x) 2 μ :=
    mem.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hq.le)
  have affine (d : ℝ) : MemLp (fun x => a+d*x) Q μ := (memLp_const a).add (mem.const_smul d)
  have intX := two.integrable one_le_two
  have neg (g : ℝ → ℝ) (hg : Continuous g) : (∫ x,g (-x) ∂μ)=∫ x,g x ∂μ := by
    calc _ = ∫ x,g x ∂(μ.map (fun x : ℝ => -x)) :=
             (integral_map (by fun_prop) hg.aestronglyMeasurable).symm
         _ = _ := by rw [sym.map_eq]
  have mean : (∫ x : ℝ,x ∂μ)=0 := by
    have H := neg id continuous_id; simp only [id_eq] at H
    rw [integral_neg (fun x : ℝ => x)] at H; linarith
  have norm2 (f : ℝ → ℝ) (mf : MemLp f 2 μ) : lpNorm f 2 μ^2=∫ x,f x^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by norm_num)
      mf.aestronglyMeasurable]
    norm_num [← sqrt_eq_rpow,Real.norm_eq_abs,sq_abs,integral_nonneg fun x => sq_nonneg (f x)]
  have cpos : 0<C := by
    have M : lpNorm (fun x : ℝ => x) 2 μ ≤ C := ENNReal.toReal_mono mem.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast ENNReal.ofReal_le_ofReal hq.le))
    have H := norm2 _ two; rw [unit] at H
    nlinarith [lpNorm_nonneg (f := fun x : ℝ => x) (p := 2) (μ := μ)]
  let d := b/C
  have iq := mem.integrable_norm_rpow'
  simp only [ENNReal.toReal_ofReal qp.le,Real.norm_eq_abs] at iq
  have power (x : ℝ) : |x^2|^(q/2)=|x|^q := by
    rw [abs_pow, ← rpow_natCast_mul (abs_nonneg _)]; congr 1; push_cast; ring
  have square : MemLp (fun x : ℝ => x^2) h μ := by
    apply (integrable_norm_rpow_iff (by fun_prop) (p := h) (by dsimp [h]; positivity)
      (by simp [h])).mp
    simpa only [Real.norm_eq_abs,h,ENNReal.toReal_ofReal (by linarith : 0≤q/2),power] using iq
  let Y := fun x : ℝ => a^2+d^2*x^2
  have ym : MemLp Y h μ := (memLp_const (a^2)).add (square.const_smul (d^2))
  have NN (f : ℝ → ℝ) (s : ℝ) (ms : 0<s) (m : MemLp f (ENNReal.ofReal s) μ) :
      lpNorm f (ENNReal.ofReal s) μ=(∫ x,|f x|^s ∂μ)^s⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) m.aestronglyMeasurable]
    simp [ms.le]
  have xnorm : lpNorm (fun x : ℝ => x^2) h μ=C^2 := by
    rw [NN _ _ (by linarith) square]; simp_rw [power]; dsimp only [C]; rw [NN _ _ qp mem,
      ← rpow_mul_natCast (integral_nonneg fun x => rpow_nonneg (abs_nonneg x) _)]
    congr 1; push_cast; field_simp
  have upper : lpNorm Y h μ≤a^2+b^2 := by
    have H := lpNorm_add_le (g := d^2 • (fun x : ℝ => x^2)) (memLp_const (μ := μ) (p := h) (a^2))
      (show 1≤h by dsimp [h]; exact_mod_cast ENNReal.ofReal_le_ofReal (show 1≤q/2 by linarith))
    rw [lpNorm_const' (by dsimp [h]; positivity) (by simp [h]),lpNorm_const_smul,xnorm] at H
    have eq : Y=((fun _ : ℝ => a^2)+d^2 • (fun x : ℝ => x^2)) := by funext x; rfl
    rw [eq]; simpa [Real.norm_eq_abs,abs_of_nonneg, d,cpos.ne',div_pow] using H
  let F := fun x : ℝ => a+r*b*x; let N := fun x : ℝ => |F x|^q
  have ni : Integrable N μ := by simpa [N,F,Q,qp.le] using (affine (r*b)).integrable_norm_rpow'
  have ni' : Integrable (fun x => N (-x)) μ := sym.integrable_comp_of_integrable ni
  have Ynn x : 0≤Y x := by dsimp [Y]; positivity
  have yi : Integrable (fun x => Y x^(q/2)) μ := by
    simpa [h,Real.norm_eq_abs,abs_of_nonneg (Ynn _),show 0≤q/2 by linarith] using
      ym.integrable_norm_rpow'
  have lower : (∫ x,N x ∂μ) ≤ ∫ x,Y x^(q/2) ∂μ := by
    have eq : (∫ x,(N x+N (-x))/2 ∂μ)=∫ x,N x ∂μ := by
      rw [integral_div,integral_add ni ni',neg N (by dsimp [N,F]; fun_prop)]; ring
    rw [← eq]; apply integral_mono ((ni.add ni').div_const _) yi; intro x
    convert fair_affine a (d*x) q hq using 1 <;> dsimp [N,F,r,d,Y] <;> congr 2 <;> ring
  have lim := rpow_le_rpow (integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _) lower
    (by positivity : 0≤(q/2)⁻¹)
  have Yeq : lpNorm Y h μ=(∫ x,Y x^(q/2) ∂μ)^(q/2)⁻¹ := by
    rw [NN _ _ (by linarith) ym]; simp only [abs_of_nonneg (Ynn _)]
  rw [← Yeq] at lim; apply (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
  rw [NN _ _ qp (affine _), ← rpow_mul_natCast (integral_nonneg fun x => by positivity),
    norm2 _ ((affine _).mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hq.le))]
  have rhs : (∫ x,(a+b*x)^2 ∂μ)=a^2+b^2 := by
    have I : Integrable (fun x => a^2+(2*a*b)*x) μ :=
      integrable_const_add_iff.mpr (intX.const_mul _)
    simp_rw [show ∀ x : ℝ,(a+b*x)^2=a^2+2*a*b*x+b^2*x^2 by intro; ring]
    rw [integral_add I (two.integrable_sq.const_mul _),
      integral_add (integrable_const _) (intX.const_mul _),
      integral_const_mul (2*a*b) (fun x : ℝ => x),
      integral_const_mul (b^2) (fun x : ℝ => x^2),unit,mean]
    simp
  rw [rhs]; convert lim.trans upper using 2; push_cast; field_simp

end MathlibExt.Complexity
