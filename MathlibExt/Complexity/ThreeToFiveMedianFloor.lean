/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

private theorem medianMinorant (p x : ℝ) (p0 : 0 ≤ p) (p1 : p ≤ 1 / 2)
    (root : 0 ≤ 1 - 2 * p - 4 * p ^ 2) (box : x ∈ Icc (0 : ℝ) 1) :
    let A := fun z : ℝ => 3*z^2-2*z^3
    let B := fun z : ℝ => 6*z^5-15*z^4+10*z^3
    B p+5*p*(1-p)*(A x-A p)≤B x := by
  intro A B; let F := fun z => B z-(5*p*(1-p))*A z
  let V := fun z => 30*z*(1-z)*(z-p)*(1-z-p)
  have der z : HasDerivAt F (V z) z := by
    have b := ((((hasDerivAt_pow 5 z).const_mul 6).sub ((hasDerivAt_pow 4 z).const_mul 15)).add
      ((hasDerivAt_pow 3 z).const_mul 10))
    have a := ((hasDerivAt_pow 2 z).const_mul 3).sub ((hasDerivAt_pow 3 z).const_mul 2)
    convert b.sub (a.const_mul (5*p*(1-p))) using 1; dsimp [F,V,A,B]; ring
  have down l u (h : ∀ z∈Set.Ioo l u,V z≤0) : AntitoneOn F (Icc l u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l u) (by dsimp [F,A,B]; fun_prop)
      (fun z _ => (der z).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]; intro z hz; rw [(der z).deriv]; exact h z hz
  have hl : AntitoneOn F (Icc 0 p) := down _ _ (by
    intro z hz; dsimp only [V]; apply mul_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonneg_of_nonpos
        (by positivity [show 0≤1-z by linarith only [hz.2,p1],hz.1])
        (by linarith only [hz.2])
    · linarith only [hz.2,p1])
  have hm : MonotoneOn F (Icc p (1-p)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by dsimp [F,A,B]; fun_prop)
      (fun z _ => (der z).differentiableAt.differentiableWithinAt)
    rw [interior_Icc]; intro z hz; rw [(der z).deriv]; dsimp only [V]
    positivity [show 0≤z by linarith only [hz.1,p0],show 0≤1-z by linarith only [hz.2,p0],
      sub_nonneg.mpr hz.1.le,show 0≤1-z-p by linarith only [hz.2]]
  have hr : AntitoneOn F (Icc (1-p) 1) := down _ _ (by
    intro z hz; dsimp only [V]; apply mul_nonpos_of_nonneg_of_nonpos
    · positivity [show 0≤z by linarith only [hz.1,p1],sub_nonneg.mpr hz.2.le,
        show 0≤z-p by linarith only [hz.1,p1]]
    · linarith only [hz.1])
  have endpoint : F p≤F 1 := by
    dsimp only [F,A,B]; nlinarith only [mul_nonneg
      (pow_nonneg (show 0≤1-p by linarith only [p1]) 3) root]
  have h : F p≤F x := by
    rcases le_total x p with e|e
    · exact hl ⟨box.1,e⟩ ⟨p0,le_rfl⟩ e
    rcases le_total x (1-p) with l|l
    · exact hm ⟨le_rfl,by linarith only [p1]⟩ ⟨e,l⟩ e
    · exact endpoint.trans (hr ⟨l,box.2⟩ ⟨by linarith only [p0],le_rfl⟩ box.2)
  dsimp only [F] at h; linarith only [h]

/-- **A three-observation median fixes a sharp lower envelope for the five-observation median.**
At a fixed cutoff, each panel has a latent exceedance probability in $[0,1]$ and independent
observations conditional on that probability. The distribution over a finite set of panel
types has nonnegative weights summing to one. Let $A,B$ be the probabilities of exceeding
the cutoff for the median of three or five observations from a homogeneous type. Suppose
the reported three-observation frequency is $A(m)$ for $0\le m\le1$. The least possible
five-observation frequency is $B(b)+5b(1-b)(A(m)-A(b))$, where
$b=\min(m,(\sqrt5-1)/4)$. Below the switch a homogeneous panel attains the bound; above it
a mixture of the switch type and the certain-exceedance type attains it. No observed
individual exceedance frequency is assumed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite product sampling.
The heterogeneous median-frequency envelope is derived here. -/
theorem three_to_five_median_floor (m : ℝ) (hm : m ∈ Icc (0 : ℝ) 1) :
    let A := fun z : ℝ => 3*z^2-2*z^3
    let B := fun z : ℝ => 6*z^5-15*z^4+10*z^3
    let c := (Real.sqrt 5-1)/4; let b := min m c
    let bound := B b+5*b*(1-b)*(A m-A b)
    (∀ (n : ℕ) (w x : Fin n → ℝ),(∀ i,0≤w i ∧ x i∈Icc (0:ℝ) 1) →
      (∑ i,w i)=1 → (∑ i,w i*A (x i))=A m → bound≤∑ i,w i*B (x i)) ∧
      ∃ w∈Icc (0:ℝ) 1,(1-w)*A b+w=A m ∧ (1-w)*B b+w=bound ∧ (m≤c → w=0) := by
  intro A B c b bound; have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have rt := Real.sqrt_nonneg 5
  have c0 : 0<c := by
    dsimp only [c]; by_contra! h; have le : Real.sqrt 5≤1 := by linarith only [h]
    nlinarith only [sq,mul_self_le_mul_self rt le]
  have ch : c<1/2 := by
    dsimp only [c]; by_contra! h; have le : 3≤Real.sqrt 5 := by linarith only [h]
    nlinarith only [sq,mul_self_le_mul_self (by norm_num) le]
  have eq : 1-2*c-4*c^2=0 := by dsimp only [c]; linear_combination -sq/4
  have b0 : 0≤b := le_min hm.1 c0.le; have bc : b≤c := min_le_right ..
  have h : 0≤1-2*b-4*b^2 := by nlinarith only [eq,bc,mul_self_le_mul_self b0 bc]
  let slope := 5*b*(1-b)
  constructor
  · intro n w x ok total mean
    have points i : w i*(B b+slope*(A (x i)-A b))≤w i*B (x i) :=
      mul_le_mul_of_nonneg_left (medianMinorant b _ b0 (bc.trans ch.le) h (ok i).2) (ok i).1
    have agg := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => points i)
    have linear (p q s a : ℝ) : p*(q+s*(a-A b))=q*p+s*(p*a)-(s*A b)*p := by ring
    simp_rw [linear] at agg; rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
      total,mean] at agg; change B b+slope*(A m-A b)≤_; linarith only [agg]
  · by_cases e : m≤c
    · have z : b=m := min_eq_left e; exact ⟨0,by norm_num,by rw [z]; ring,
        by dsimp only [bound]; rw [z]; ring,fun _ => rfl⟩
    have z : b=c := min_eq_right (le_of_not_ge e)
    have one : 0<1-A b := by
      have id : 1-A b=(1-b)^2*(1+2*b) := by dsimp [A]; ring
      rw [id]; positivity [show 0<1-b by linarith only [bc,ch]]
    have monot a d (pa : a∈Icc (0:ℝ) 1) (pd : d∈Icc (0:ℝ) 1) (ad : a≤d) : A a≤A d := by
      have fac : A d-A a=(d-a)*(2*a*(1-a)+2*d*(1-d)+a*(1-d)+d*(1-a)) := by dsimp [A]; ring
      apply sub_nonneg.mp; rw [fac]; positivity [sub_nonneg.mpr ad,pa.1,pd.1,
        sub_nonneg.mpr pa.2,sub_nonneg.mpr pd.2]
    have inc := monot b m ⟨b0,(min_le_left ..).trans hm.2⟩ hm (min_le_left ..)
    have cap : A m≤1 := (monot m 1 hm (by norm_num) hm.2).trans_eq (by dsimp [A]; norm_num)
    let w := (A m-A b)/(1-A b); have w0 : 0≤w := div_nonneg (sub_nonneg.mpr inc) one.le
    have top : w≤1 := (div_le_one one).mpr (by linarith only [cap])
    have wt : w*(1-A b)=A m-A b := div_mul_cancel₀ _ one.ne'
    have touch : 1-B b=slope*(1-A b) := by
      dsimp only [slope,A,B]; rw [z]; linear_combination (1-c)^3*eq
    refine ⟨w,⟨w0,top⟩,by linear_combination wt,?_,fun bad => (e bad).elim⟩
    change (1-w)*B b+w=B b+slope*(A m-A b); linear_combination w*touch+slope*wt

end MathlibExt.Probability
