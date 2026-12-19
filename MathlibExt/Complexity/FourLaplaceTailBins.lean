/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset MeasureTheory
open scoped BigOperators

/-- **Four normalized tail bins locate a hidden asymmetric Laplace knot.**
On the left of a knot $m\in[0,1]$ use density proportional to $e^{a(x-m)}$; on the right
use $e^{b(m-x)}$, with one common height and $a,b>0$. Discard everything except the
two unit bins adjoining the gap on each side. Their jointly normalized masses identify
both decay rates and $m$. In particular, the discarded mass need not be known.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up a positive probability distribution on a
finite space. Recovery of a hidden knot and asymmetric decay rates from two bins on either side
of a censoring gap is proved here. -/
theorem four_laplace_tail_bins (a b m A B M : ℝ) (pa : 0 < a) (pb : 0 < b)
    (pA : 0 < A) (pB : 0 < B) :
    let bin := fun k m l : ℝ => ∫ x in l..l+1,exp (k*(x-m))
    let W := fun a b m => (![bin a m (-2),bin a m (-1),bin (-b) m 1,bin (-b) m 2] : Fin 4 → ℝ)
    let H := fun a b m i => W a b m i/(∑ j,W a b m j)
    (H a b m=H A B M ↔ a=A ∧ b=B ∧ m=M) := by
  intro bin W H
  have eval k z l (nk : k≠0) : bin k z l=exp (k*(l-z))*((exp k-1)/k) := by
    have der x : HasDerivAt (fun x : ℝ => exp (k*(x-z))/k) (exp (k*(x-z))) x := by
      have e := (((hasDerivAt_id x).sub_const z).const_mul k).exp.div_const k
      convert e using 1 <;> dsimp; field_simp [nk]
    dsimp only [bin]; rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [show k*(l+1-z)=k*(l-z)+k by ring,exp_add]; ring
  have pos k m l : 0<bin k m l := by
    by_cases zero : k=0
    · subst k; simp [bin]
    rw [eval k m l zero]; apply mul_pos (exp_pos _); rcases lt_or_gt_of_ne zero with h|h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
    · exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h
  have shift k m l (nk : k≠0) : bin k m (l+1)=exp k*bin k m l := by
    rw [eval k m _ nk,eval k m _ nk,show k*(l+1-m)=k+k*(l-m) by ring,exp_add]; ring
  have move k m M l (nk : k≠0) : bin k M l=exp (k*(m-M))*bin k m l := by
    rw [eval k M _ nk,eval k m _ nk,show k*(l-M)=k*(m-M)+k*(l-m) by ring,exp_add]; ring
  have norm a b m : 0<(∑ j,W a b m j) := by
    apply sum_pos _ univ_nonempty; intro i _; fin_cases i <;> apply pos
  constructor
  · intro obs; let s := (∑ j,W A B M j)/(∑ j,W a b m j)
    have ps : 0<s := div_pos (norm _ _ _) (norm _ _ _)
    have cell i : W A B M i=s*W a b m i := by
      have e := (div_eq_div_iff (norm _ _ _).ne' (norm _ _ _).ne').mp (congrFun obs i)
      dsimp only [s]; field_simp [(norm a b m).ne']; linear_combination -e
    have l : bin A M (-2)=s*bin a m (-2) := cell 0
    have l' : bin A M (-1)=s*bin a m (-1) := cell 1
    have r : bin (-B) M 1=s*bin (-b) m 1 := cell 2
    have r' : bin (-B) M 2=s*bin (-b) m 2 := cell 3
    have e k z (nk : k≠0) : bin k z (-1)=exp k*bin k z (-2) := by
      convert shift k z (-2) nk using 1; norm_num
    rw [e _ _ pA.ne',e _ _ pa.ne',l] at l'
    have ak : a=A := exp_injective (by
      apply mul_right_cancel₀ (mul_pos ps (pos a m (-2))).ne'; linear_combination -l')
    rw [show (2:ℝ)=1+1 by norm_num,shift _ _ _ (neg_ne_zero.mpr pB.ne'),
      shift _ _ _ (neg_ne_zero.mpr pb.ne'),r] at r'
    have bk : -b= -B := exp_injective (by
      apply mul_right_cancel₀ (mul_pos ps (pos (-b) m 1)).ne'; linear_combination -r')
    have eq : b=B := by linarith only [bk]
    subst A; subst B
    rw [move a m M (-2) pa.ne'] at l; rw [move (-b) m M 1 (neg_ne_zero.mpr pb.ne')] at r
    have v := exp_injective ((mul_right_cancel₀ (pos _ _ _).ne' l).trans
      (mul_right_cancel₀ (pos _ _ _).ne' r).symm)
    refine ⟨rfl,rfl,?_⟩; apply sub_eq_zero.mp; apply mul_left_cancel₀ (add_pos pa pb).ne'
    linear_combination v
  · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability
