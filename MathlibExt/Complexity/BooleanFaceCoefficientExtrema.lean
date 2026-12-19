/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import MathlibExt.Order.IncidenceAlgebra.MoebiusInversion
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset

/-- **The top face coefficient has maximal magnitude exactly on the two parity checkerboards.**
Let $f$ be a zero-one function on the finite subsets of $I$ (a Boolean function of $0/1$ inputs),
written with integer coefficients $c_T$ as $f(R)=\sum_{T⊆R}c_T$ for every $R$. Fix a nonempty
finite $S⊆I$, and consider the positive-dimensional face of inputs $R⊆S$, where every coordinate
outside $S$ is fixed to zero. Then $-2^{|S|-1}≤c_S≤2^{|S|-1}$. Moreover $c_S=2^{|S|-1}$ exactly
when, for every $R⊆S$, $f(R)=1$ if $|S|-|R|$ is even and $f(R)=0$ otherwise; and
$c_S=-2^{|S|-1}$ exactly when $f(R)=0$ if $|S|-|R|$ is even and $f(R)=1$ otherwise, for every
$R⊆S$. The values of $f$ off this face play no role.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercises 1.9(c), p. 36, and 6.10(a), p. 164, which respectively ask for
an integer coefficient bound and the alternating subset formula. The sharp degree-dependent
bound and the classification of its two equality cases on each nonempty face are proved here. -/
theorem boolean_face_coefficient_extrema {I : Type*} (f c : Finset I → ℤ)
    (bit : ∀ R, f R = 0 ∨ f R = 1) (rep : ∀ R, f R = ∑ T ∈ R.powerset, c T)
    (S : Finset I) (nonempty : S.Nonempty) :
    let sign := fun R : Finset I => (-1:ℤ)^S.card*(-1:ℤ)^R.card
    let mask := fun R => if sign R=1 then (1:ℤ) else 0
    let H := (2:ℤ)^(S.card-1)
    (-H) ≤ c S ∧ c S ≤ H ∧ (c S=H ↔ ∀ R∈S.powerset, f R=mask R) ∧
      (c S= -H ↔ ∀ R∈S.powerset, f R=1-mask R) := by
  classical
  intro sign mask H
  have values R : sign R=1 ∨ sign R= -1 := by
    dsimp only [sign]; rw [← pow_add]; exact neg_one_pow_eq_or ..
  have repr : (∑ R∈S.powerset,sign R*f R)=c S := by
    have rep' : ∀ x, f x = ∑ y ∈ Iic x, c y := fun x => by rw [Iic_eq_powerset]; exact rep x
    rw [IncidenceAlgebra.moebius_inversion_bot c f rep' S, Iic_eq_powerset]
    refine sum_congr rfl fun R hR => ?_
    have hRS := mem_powerset.mp hR
    rw [MathlibExt.Order.IncidenceAlgebra.MoebiusInversion.mu_finset_of_subset hRS]
    dsimp only [sign]
    have hb : (-1 : ℤ) ^ R.card * (-1) ^ R.card = 1 := by rw [← mul_pow]; simp
    rw [← card_sdiff_add_card_eq_card hRS, pow_add]
    linear_combination ((-1 : ℤ) ^ (S \ R).card * f R) * hb
  have zero : (∑ R∈S.powerset,sign R)=0 := by
    dsimp only [sign]; rw [← mul_sum,sum_powerset_neg_one_pow_card_of_nonempty nonempty,mul_zero]
  have twice : ((S.powerset.card:ℕ):ℤ)=2*H := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]; dsimp only [H]
    have h := card_pos.mpr nonempty; rw [← pow_succ']; congr 1; omega
  have count : (∑ R∈S.powerset,mask R)=H := by
    have eq R : sign R=2*mask R-1 := by rcases values R with v|v <;> simp [mask,v]
    rw [sum_congr rfl (fun R _ => eq R),sum_sub_distrib,← mul_sum,
      sum_const,nsmul_eq_mul,twice] at zero
    omega
  have up R : 0≤mask R-sign R*f R ∧ (mask R-sign R*f R=0 ↔ f R=mask R) := by
    rcases values R with s|s <;> rcases bit R with v|v <;> norm_num [s,v,mask]
  have low R : 0≤sign R*f R+(1-mask R) ∧ (sign R*f R+(1-mask R)=0 ↔ f R=1-mask R) := by
    rcases values R with s|s <;> rcases bit R with v|v <;> norm_num [s,v,mask]
  have u : ∑ R∈S.powerset,(mask R-sign R*f R)=H-c S := by rw [sum_sub_distrib,count,repr]
  have l : ∑ R∈S.powerset,(sign R*f R+(1-mask R))=c S+H := by
    rw [sum_add_distrib,sum_sub_distrib,repr,count,sum_const,nsmul_eq_mul,twice]; ring
  have nn := sum_nonneg (s := S.powerset) (fun R _ => (low R).1)
  have np := sum_nonneg (s := S.powerset) (fun R _ => (up R).1)
  rw [u] at np; rw [l] at nn; refine ⟨by omega,by omega,?_,?_⟩
  · rw [show c S=H ↔ H-c S=0 by omega,← u,sum_eq_zero_iff_of_nonneg (fun R _ => (up R).1)]
    simp_rw [(up _).2]
  · rw [show c S= -H ↔ c S+H=0 by omega,← l,sum_eq_zero_iff_of_nonneg (fun R _ => (low R).1)]
    simp_rw [(low _).2]

end MathlibExt.Complexity
