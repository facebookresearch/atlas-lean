/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

namespace InformationTheory
open Finset Set

/-- **Only the extreme likelihood ratios set the worst log regret of a two-forecast mixture.**
Two positive finite predictive laws $p,q$ sum to one. Their likelihood ratios run from
$l<1$ to $h>1$. Compare a forecast to the better probability at each outcome, using the
ratio of that probability to the forecast (its logarithm is log-loss regret). Among mixtures
$w p+(1-w)q$ the unique minimax weight on $p$ is $(h-1)/(h(1-l)+h-1)$. The unrestricted
optimum factor is $Z=\sum_i\max(p_i,q_i)$, attained by normalizing the envelope. Restricting
to mixtures costs nothing exactly when every outcome has ratio either $l$ or $h$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.19, p. 270, asks about batch regret in prediction.
Proved here: the best fixed mixing weight and its comparison with the unrestricted envelope.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem extreme_ratio_log_pool_regret {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (pp : ∀ i, 0 < p i) (qp : ∀ i, 0 < q i) (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1)
    (a b : ι) (lo : ∀ i, p a / q a ≤ p i / q i) (hi : ∀ i, p i / q i ≤ p b / q b)
    (al : p a < q a) (bh : q b < p b) :
    let l := p a/q a; let h := p b/q b; let w := (h-1)/(h*(1-l)+h-1)
    let M := fun t i => t*p i+(1-t)*q i; let U := fun i => max (p i) (q i)
    let e := 1/(w*l+1-w); let Z := ∑ i,U i
    w∈Ioo (0:ℝ) 1 ∧ (∀ i,U i≤e*M w i) ∧
      (∀ t∈Icc (0:ℝ) 1,∀ c,(∀ i,U i≤c*M t i) → e≤c ∧ (c=e → t=w)) ∧
      (∀ (r : ι → ℝ) c,(∑ i,r i)=1 → (∀ i,U i≤c*r i) → Z≤c) ∧
      (∑ i,U i/Z)=1 ∧ Z≤e ∧ (Z=e ↔ ∀ i,p i/q i=l ∨ p i/q i=h) := by
  intro l h w M U e Z
  have lp : 0<l := div_pos (pp _) (qp _); have lu : l<1 := (div_lt_one (qp _)).mpr al
  have hp : 1<h := (one_lt_div (qp _)).mpr bh; have hpos := zero_lt_one.trans hp
  have den : 0<h*(1-l)+h-1 := by nlinarith only [hp,mul_pos hpos (sub_pos.mpr lu)]
  have wp : 0<w := div_pos (sub_pos.mpr hp) den
  have wu : w<1 := (div_lt_one den).mpr (by nlinarith only [mul_pos hpos (sub_pos.mpr lu)])
  have d : 0<w*l+1-w := by nlinarith only [mul_pos wp lp,wu]
  have ep : 0<e := one_div_pos.mpr d
  have l₀ : e*(w*l+1-w)=1 := div_mul_cancel₀ _ d.ne'
  have h₀ : e*(w*h+1-w)=h := by
    have z : w*(h*(1-l)+h-1)=h-1 := div_mul_cancel₀ _ den.ne'
    have x : w*h+1-w=h*(w*l+1-w) := by linarith only [z]
    rw [x]; linarith only [congrArg (fun t : ℝ => h*t) l₀]
  have s₀ : 0<1-e*w := by
    have eq : h*(1-e*w)=e*(1-w) := by linarith only [h₀]
    exact pos_of_mul_pos_right (eq ▸ mul_pos ep (sub_pos.mpr wu)) hpos.le
  have bounds i : q i≤e*M w i ∧ p i≤e*M w i := by
    have x := (le_div_iff₀ (qp i)).mp (lo i); have y := (div_le_iff₀ (qp i)).mp (hi i)
    dsimp only [M]; constructor
    · nlinarith only [mul_nonneg (mul_pos ep wp).le (sub_nonneg.mpr x),
        congrArg (fun z : ℝ => q i*z) l₀]
    · nlinarith only [mul_nonneg s₀.le (sub_nonneg.mpr y),congrArg (fun z : ℝ => q i*z) h₀]
  have upper i : U i≤e*M w i := max_le (bounds i).2 (bounds i).1
  have exactAt i : U i=e*M w i ↔ p i/q i=l ∨ p i/q i=h := by
    have one : q i=e*M w i ↔ p i/q i=l := by
      rw [div_eq_iff (qp i).ne']; dsimp only [M]; have t := congrArg (fun z : ℝ => q i*z) l₀
      constructor
      · intro eq; apply (mul_left_cancel₀ (mul_pos ep wp).ne'); linarith only [eq,t]
      · intro eq; rw [eq]; linarith only [t]
    have two : p i=e*M w i ↔ p i/q i=h := by
      rw [div_eq_iff (qp i).ne']; dsimp only [M]; have t := congrArg (fun z : ℝ => q i*z) h₀
      constructor
      · intro eq; apply (mul_left_cancel₀ s₀.ne'); linarith only [eq,t]
      · intro eq; rw [eq]; linarith only [t]
    dsimp only [U]; constructor
    · intro h; rcases le_total (p i) (q i) with x|x
      · exact Or.inl (one.mp ((max_eq_right x).symm.trans h))
      · exact Or.inr (two.mp ((max_eq_left x).symm.trans h))
    · rintro (h|h)
      · exact le_antisymm (upper i) ((one.mpr h).ge.trans (le_max_right _ _))
      · exact le_antisymm (upper i) ((two.mpr h).ge.trans (le_max_left _ _))
  have norm t : (∑ i,M t i)=1 := by
    dsimp only [M]; rw [sum_add_distrib,←mul_sum,←mul_sum,pn,qn]; ring
  have Zp : 0<Z := sum_pos (fun i _ => (pp i).trans_le (le_max_left _ _)) ⟨a,mem_univ _⟩
  have univBound (r : ι → ℝ) c (n : ∑ i,r i=1) (ok : ∀ i,U i≤c*r i) : Z≤c := by
    have h := sum_le_sum (s:=univ) (fun i _ => ok i); rwa [←mul_sum,n,mul_one] at h
  refine ⟨⟨wp,wu⟩,upper,?_,univBound,?_,univBound _ _ (norm w) upper,?_⟩
  · intro t ht c cap; have wc i : 0<M t i := by
      dsimp only [M]; rcases eq_or_lt_of_le ht.1 with eq|ps
      · rw [←eq]; simpa using qp i
      · exact add_pos_of_pos_of_nonneg (mul_pos ps (pp i))
          (mul_nonneg (sub_nonneg.mpr ht.2) (qp i).le)
    have ea : U a=e*M w a := (exactAt a).mpr (Or.inl rfl)
    have eb : U b=e*M w b := (exactAt b).mpr (Or.inr rfl)
    have more (ne : t≠w) : e<c := by
      rcases lt_or_gt_of_ne ne with less|more
      · have z : M t b<M w b := by
          dsimp only [M]; nlinarith only [mul_pos (sub_pos.mpr less) (sub_pos.mpr bh)]
        have best := cap b; rw [eb] at best
        exact (mul_lt_mul_iff_left₀ (wc b)).mp ((mul_lt_mul_of_pos_left z ep).trans_le best)
      · have z : M t a<M w a := by
          dsimp only [M]; nlinarith only [mul_pos (sub_pos.mpr more) (sub_pos.mpr al)]
        have best := cap a; rw [ea] at best
        exact (mul_lt_mul_iff_left₀ (wc a)).mp ((mul_lt_mul_of_pos_left z ep).trans_le best)
    by_cases eq : t=w
    · subst t; have h := cap a; rw [ea] at h
      exact ⟨(mul_le_mul_iff_left₀ (wc a)).mp h,fun _ => rfl⟩
    · exact ⟨(more eq).le,fun z => False.elim ((more eq).ne' z)⟩
  · rw [←sum_div]; exact div_self Zp.ne'
  · have z : (∑ i,(e*M w i-U i))=e-Z := by rw [sum_sub_distrib,←mul_sum,norm,mul_one]
    constructor
    · intro eq i
      have zero := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (upper i))).mp
        (z.trans (sub_eq_zero.mpr eq.symm)) i (mem_univ _)
      exact (exactAt i).mp (sub_eq_zero.mp zero).symm
    · intro all
      have zero : (∑ i,(e*M w i-U i))=0 :=
        sum_eq_zero (fun i _ => sub_eq_zero.mpr ((exactAt i).mpr (all i)).symm)
      linarith only [z,zero]

end InformationTheory
