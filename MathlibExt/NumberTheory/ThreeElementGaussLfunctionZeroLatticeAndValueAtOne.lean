/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The function-field Gauss-character L-function over the field of three elements -/

namespace MetaMathlibExt
open Complex Finset
private abbrev F := ZMod 3
private def quad (a : F) : ℤ := if a=0 then 0 else if a=1 then 1 else -1
private noncomputable abbrev ψ := (ZMod.stdAddChar : AddChar F ℂ)
private noncomputable abbrev w (a b : F) : ℂ := (quad a:ℂ)*ψ (b/a)
private lemma lin : (∑ a : F, w a 1)=I*Real.sqrt 3 := by
  let z := ψ 1
  have H : z= -1/2+(Real.sqrt 3:ℂ)/2*I := by
    change (ZMod.toCircle (1:F):ℂ)=_; rw [ZMod.toCircle_apply,show (1:F).val=1 by decide]
    push_cast; rw [show 2*(Real.pi:ℂ)*I*1/3= ↑(2*(Real.pi/3))*I by push_cast; ring,
      exp_mul_I,← ofReal_cos,← ofReal_sin,Real.cos_two_mul,Real.sin_two_mul,
      Real.cos_pi_div_three,Real.sin_pi_div_three]; push_cast; ring
  have A : ψ 2=z^2 := by simpa [z,nsmul_eq_mul] using ψ.map_nsmul_eq_pow 2 1
  change (∑ a : Fin 3, w a 1)=_; rw [Fin.sum_univ_succ (fun a : Fin 3 ↦ w a 1)]
  simp only [Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton]
  change w 0 1+(w 1 1+w 2 1)=_; simp only [w,show quad 0=0 by decide,show quad 1=1 by decide,
    show quad 2= -1 by decide,
    show (1:F)/2=2 by rw [div_eq_iff (by decide)]; decide,div_one,Int.cast_neg,Int.cast_one,
    Int.cast_zero,zero_mul,one_mul,zero_add,neg_one_mul]
  rw [A]; change z+-z^2=_; rw [H]
  have S : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  ring_nf; simp [I_sq,S]; ring
private lemma kill (a : F) (ha : a ≠ 0) : (∑ b : F, w a b)=0 := by
  simp only [w,div_eq_mul_inv,← Finset.mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar 3),ite_eq_right (inv_ne_zero ha)]
  simp


/-- **The function-field Gauss-character L-function over three elements has simple lattice zeros.**
Use the quadratic character of $\mathbb F_3^\times$ and the positive standard additive
character in the modulus $T^2$ parametrization. A monic linear polynomial $T+a$ has weight
$\chi(a)\psi(1/a)$; in degree at least two its first two coefficients are free. The coefficient sums
vanish in every degree at least two, so $L(s)=1+i\sqrt3\,3^{-s}$. Its zeros are exactly
$s=\tfrac12+\tfrac{2\pi i(k-1/4)}{\log 3}$ for $k\in\mathbb Z$, each simple, and $L(1)=1+i/\sqrt3$.

Source: K. Conrad, [*L-functions for Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/LfunctionGaussJacobi.pdf),
§§1–2, pp. 1–3; [*Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf),
Appendix A, p. 18. The explicit lattice, simplicity and special value are derived here. -/
public theorem three_element_gauss_lfunction_zero_lattice_and_value_at_one :
    let W (a b : ZMod 3) : ℂ := (if a=0 then 0 else if a=1 then 1 else -1)*ZMod.stdAddChar (b/a)
    let L (s : ℂ) := 1+(∑ a : ZMod 3, W a 1)*(3:ℂ)^(-s)
    (∀ n : ℕ, (∑ a : ZMod 3, ∑ b : ZMod 3, ∑ _ : Fin n → ZMod 3, W a b)=0) ∧
    (∀ s, L s=1+I*Real.sqrt 3*(3:ℂ)^(-s)) ∧ L 1=1+I/Real.sqrt 3 ∧
    (∀ s, L s=0 ↔ ∃ k : ℤ, s=1/2+2*Real.pi*I*(k-1/4)/Real.log 3) ∧
    ∀ s, L s=0 → HasDerivAt L (Real.log 3:ℂ) s := by
  let W (a b : F) : ℂ := (if a=0 then 0 else if a=1 then 1 else -1)*ψ (b/a)
  have eq (a b : F) : W a b=w a b := by simp [W,w,quad]
  let r : ℂ := Real.sqrt 3; let d : ℂ := Real.log 3
  have R : r^2=3 := by dsimp [r]; exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have rn : r≠0 := ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  have dn : d≠0 := ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have log3 : Complex.log 3=d := (ofReal_log (by norm_num : (0:ℝ)≤3)).symm
  have C : (∑ a : F, W a 1)=I*r := by simp_rw [eq]; exact lin
  let L (s : ℂ) := 1+(I*r)*exp (-s*d)
  have LL (s : ℂ) : 1+(∑ a : F, W a 1)*(3:ℂ)^(-s)=L s := by
    rw [C,cpow_def_of_ne_zero (by norm_num),log3]; dsimp [L]; ring_nf
  have phase : exp (d/2-Real.pi/2*I)= -I*r := by
    have T : exp (d/2)=r := by
      change exp ((Real.log 3:ℂ)/2)=_
      rw [← ofReal_ofNat,← ofReal_div,← Real.log_sqrt (by norm_num),
        ← ofReal_exp,Real.exp_log (Real.sqrt_pos_of_pos (by norm_num))]
    rw [sub_eq_add_neg,exp_add,T,exp_neg,exp_pi_div_two_mul_I,inv_I]; ring
  have root (s : ℂ) : L s=0 ↔ exp (s*d)= -I*r := by
    dsimp [L]; rw [neg_mul,exp_neg]; constructor <;> intro h <;> field_simp at * <;>
      linear_combination h
  refine ⟨?_,fun s ↦ by change 1+(∑ a, W a 1)*_=_; rw [C],?_,?_,?_⟩
  · intro n; change (∑ a, ∑ b, ∑ _ : Fin n → F, W a b)=0
    simp_rw [eq,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]; apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero; intro a _; by_cases h : a=0
    · subst a; simp [quad]
    · simpa only [w,← Finset.mul_sum] using kill a h
  · change 1+(∑ a, W a 1)*(3:ℂ)^(-(1:ℂ))=1+I/r
    rw [C,cpow_neg_one]; field_simp; linear_combination I*R
  · intro s; change 1+(∑ a, W a 1)*_=0 ↔ _; rw [LL,root,← phase,exp_eq_exp_iff_exists_int]
    apply exists_congr; intro k
    change s*d=_ ↔ s=1/2+2*Real.pi*I*((k:ℂ)-1/4)/d
    field_simp [dn]; constructor
    · intro h; linear_combination 4*h
    · intro h; linear_combination h/4
  · intro s h; change 1+(∑ a, W a 1)*_=0 at h; rw [LL] at h
    have H : I*r*exp (-s*d)= -1 := by unfold L at h; linear_combination h
    have deriv := ((((hasDerivAt_id s).neg.mul_const d).cexp.const_mul (I*r)).const_add 1)
    have E : (fun t : ℂ ↦ 1+(∑ a, W a 1)*(3:ℂ)^(-t))=L := funext LL
    change HasDerivAt (fun t : ℂ ↦ 1+(∑ a, W a 1)*(3:ℂ)^(-t)) d s
    rw [E]; have deq : d=I*r*(exp (-s*d)*(-1*d)) := by linear_combination d*H
    rw [deq]; exact deriv

end MetaMathlibExt
