/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Polynomial words under majority selection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan encodes polynomial messages by evaluations. The biased
selector and its median-versus-single calibration ambiguity are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.MedianSelectorPolynomialTwin
open Polynomial Finset

/-- **First two single-selection moments and the mean after three-way selection.**
A site has two symbol levels $z,z+d$. A selector returns the second level with
chance $p$; the median of three independent selections returns it if at least two
select it, regardless of which level is larger. The middle readout is the variance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluation symbols. The two-word majority selector
and its three readouts are defined here. -/
def panel (p z d : ℝ) := (z+p*d,p*(1-p)*d^2,z+(3*p^2-2*p^3)*d)

/-- **One alternate mixing variance exhausts the ambiguity in median-selected words.**
The base level can vary freely by key. Both contrast words are real polynomials of
degree at most $d$ with more than $d$ observed keys and a live reference contrast.
Both selectors use the named second word less than half the time with positive
probability. Equal data require the mixing variances to agree or add to one quarter,
a specific global rescaling of the contrast polynomial and the corresponding offset
at every sampled key. Conversely these conditions suffice, including at crossings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes evaluation codes. The mixing-variance twin and
its unknown-baseline polynomial calibration are derived here. -/
theorem fibers (P Q : ℝ[X]) (d : ℕ) (S : Finset ℝ) (f g : ℝ → ℝ) (p q : ℝ)
    (deg : P.natDegree ≤ d ∧ Q.natDegree ≤ d) (many : d < S.card)
    (live : ∃ x ∈ S, P.eval x ≠ 0) (mix : 0 < p ∧ p < 1 / 2 ∧ 0 < q ∧ q < 1 / 2) :
    let t := p*(1-p); let u := q*(1-q); let k := t*(1-2*p); let l := u*(1-2*q)
    (∀ x∈S,panel p (f x) (P.eval x)=panel q (g x) (Q.eval x)) ↔
      (u=t ∨ u+t=1/4) ∧ C l*Q=C k*P ∧ ∀ x∈S,f x+p*P.eval x=g x+q*Q.eval x := by
  classical
  intro t u k l; obtain ⟨pp,hp,pq,hq⟩ := mix
  have pt : 0<t := mul_pos pp (by linarith); have pu : 0<u := mul_pos pq (by linarith)
  have pk : 0<k := mul_pos pt (by linarith); have pl : 0<l := mul_pos pu (by linarith)
  have fold : t*l^2-u*k^2=t*u*(u-t)*(1-4*(u+t)) := by dsimp [k,l,t,u]; ring
  constructor
  · intro obs
    have rel x (hx : x∈S) := obs x hx; simp only [panel,Prod.mk.injEq] at rel
    have eq x (hx : x∈S) : l*Q.eval x=k*P.eval x := by
      dsimp [k,l,t,u]; linear_combination (rel x hx).2.2-(rel x hx).1
    have poly : C l*Q=C k*P := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:ℝ)) Subtype.val_injective
      · intro i; simpa only [eval_mul,eval_C] using eq i i.2
      · rw [Fintype.card_coe]; exact lt_of_le_of_lt (max_le
          ((natDegree_C_mul_le ..).trans deg.2) ((natDegree_C_mul_le ..).trans deg.1)) many
    obtain ⟨x,hx,nz⟩ := live; have z := eq x hx; have v := (rel x hx).2.1
    change t*(P.eval x)^2=u*(Q.eval x)^2 at v
    have diff : t*l^2-u*k^2=0 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 nz)
      linear_combination l^2*v+u*(l*Q.eval x+k*P.eval x)*z
    have prod : (u-t)*(1-4*(u+t))=0 := by
      apply mul_left_cancel₀ (mul_ne_zero pt.ne' pu.ne'); linear_combination diff-fold
    refine ⟨?_,poly,fun x hx ↦ (rel x hx).1⟩
    rcases mul_eq_zero.mp prod with h|h
    · exact .inl (sub_eq_zero.mp h)
    · exact .inr (by linarith)
  · rintro ⟨amb,poly,avg⟩ x hx
    have z := congrArg (eval x) poly; simp only [eval_mul,eval_C] at z
    have diff : t*l^2=u*k^2 := by
      rcases amb with h|h
      · rw [h,sub_self,mul_zero,zero_mul] at fold; rw [h]; exact sub_eq_zero.mp fold
      · rw [h] at fold; norm_num at fold; linarith only [fold]
    simp only [panel,Prod.mk.injEq]; refine ⟨avg x hx,?_,?_⟩
    · change t*(P.eval x)^2=u*(Q.eval x)^2; apply mul_left_cancel₀ (pow_ne_zero 2 pl.ne')
      linear_combination (P.eval x)^2*diff-u*(l*Q.eval x+k*P.eval x)*z
    · dsimp [l,k,t,u] at z; linear_combination avg x hx+z

end MathlibExt.InformationTheory.MedianSelectorPolynomialTwin
