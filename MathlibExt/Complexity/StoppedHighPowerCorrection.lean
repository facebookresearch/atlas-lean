/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

/-- **Unbiased high powers at an inverse-sampling stop force a signed correction.**
Stop independent common-bias trials at success number $r+1$. If the failure probability
is $x\in(0,1)$, observing $j$ failures has mass $\binom{j+r}r(1-x)^{r+1}x^j$.
To estimate $(1-x)^{r+1+d}$ for $d>0$, multiply the reciprocal binomial multiplicity
by $(-1)^j\binom dj$ for $0\le j\le d$, and use zero after that. This is the unique
correction supported on those counts and is negative at one failure. No nonnegative
correction, even one allowed unbounded support, can be unbiased at every interior bias.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes a common success bias on independent
bits. The high-power obstruction and signed finite correction after a fixed-success stop are
proved here. -/
theorem stopped_high_power_correction (r d : ℕ) (pd : 0 < d) :
    let c := fun j : ℕ => ((j+r).choose r:ℝ)
    let mass := fun (x : ℝ) j => (1-x)^(r+1)*c j*x^j
    let w := fun j : ℕ => ((-1:ℝ)^j*(d.choose j:ℝ))/c j
    let E := fun f : ℕ → ℝ => fun x : ℝ => ∑ j∈range (d+1),mass x j*f j
    (∀ x∈Set.Ioo (0:ℝ) 1,HasSum (mass x) 1) ∧
      (∀ x∈Set.Ioo (0:ℝ) 1,E w x=(1-x)^(r+1+d)) ∧
      (∀ f,(∀ x∈Set.Ioo (0:ℝ) 1,E f x=(1-x)^(r+1+d)) ↔ ∀ j≤d,f j=w j) ∧
      w 1<0 ∧ ¬∃ f : ℕ → ℝ,(∀ j,0≤f j) ∧
        ∀ x∈Set.Ioo (0:ℝ) 1,HasSum (fun j => mass x j*f j) ((1-x)^(r+1+d)) := by
  intro c mass w E; have pc j : 0<c j := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have mean x : E w x=(1-x)^(r+1+d) := by
    rw [pow_add,show (1-x)^d=((-x)+1)^d by ring,add_pow]; dsimp only [E,mass,w]; rw [mul_sum]
    apply sum_congr rfl; intro j _; field_simp [(pc j).ne']; rw [neg_pow]; ring
  refine ⟨?_,fun x _ => mean x,?_,?_,?_⟩
  · intro x hx; have h := (hasSum_choose_mul_geometric_of_norm_lt_one r
      (show ‖x‖<1 by rw [Real.norm_eq_abs,abs_of_pos hx.1]; exact hx.2)).mul_left ((1-x)^(r+1))
    convert h using 1
    · funext j; dsimp only [mass,c]; ring
    · field_simp [(sub_pos.mpr hx.2).ne']
  · intro f; constructor
    · intro h
      let P := fun (g : ℕ → ℝ) => ∑ j∈range (d+1),C (c j*g j)*X^j
      have eval g x : (P g).eval x=∑ j∈range (d+1),c j*g j*x^j := by simp [P,eval_finsetSum]
      have eq : P f=P w := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply (Set.Ioo_infinite (by norm_num : (0:ℝ)<1)).mono
        intro x hx; change (P f).eval x=(P w).eval x; rw [eval,eval]
        apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hx.2) (r+1)).ne'
        have v := (h x hx).trans (mean x).symm; dsimp only [E,mass] at v; rw [mul_sum,mul_sum]
        convert v using 1 <;> apply sum_congr rfl <;> intro j _ <;> ring
      have coef g j (hj : j≤d) : (P g).coeff j=c j*g j := by
        dsimp only [P]; rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
        rw [sum_ite_eq,ite_eq_left (mem_range.mpr (by omega))]
      intro j hj; apply mul_left_cancel₀ (pc j).ne'
      exact (coef f j hj).symm.trans ((congrArg (fun p : ℝ[X] => p.coeff j) eq).trans (coef w j hj))
    · intro h x _; rw [←mean]; dsimp only [E]; apply sum_congr rfl
      intro j hj; rw [h j (by have := mem_range.mp hj; omega)]
  · dsimp only [w]; simp only [pow_one,Nat.choose_one_right,neg_one_mul]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (Nat.cast_pos.mpr pd)) (pc 1)
  · rintro ⟨f,nf,unbiased⟩
    have scaled x (hx : x∈Set.Ioo (0:ℝ) 1) : HasSum (fun j => c j*x^j*f j) ((1-x)^d) := by
      have e := (unbiased x hx).mul_left ((1-x)^(r+1))⁻¹; rw [pow_add (1-x) (r+1) d] at e
      convert e using 1 <;> first
      | (funext j; dsimp only [mass]; field_simp [(sub_pos.mpr hx.2).ne'])
      | (field_simp [(sub_pos.mpr hx.2).ne'])
    have h := (scaled (1/3) (by constructor <;> norm_num)).tsum_eq
    have v := (scaled (2/3) (by constructor <;> norm_num)).tsum_eq
    have order : (1/3:ℝ)≤2/3 := by norm_num
    have le := (scaled (1/3) (by constructor <;> norm_num)).summable.tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) order _) (pc _).le) (nf j))
      (scaled (2/3) (by constructor <;> norm_num)).summable
    rw [h,v] at le
    exact (pow_lt_pow_left₀ (by norm_num : 1-(2/3:ℝ)<1-1/3) (by norm_num) pd.ne').not_ge le

end MathlibExt.Probability
