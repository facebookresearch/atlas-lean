/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

private lemma iid {A : Type*} [Fintype A] (n : ℕ) (u v : A → ℝ) :
    (∑ z : Fin n → A, (∏ i,u (z i))*(∏ i,v (z i)))=(∑ x,u x*v x)^n := by
  simp_rw [← prod_mul_distrib]; rw [← Fintype.prod_sum (fun (_ : Fin n) x => u x*v x)]; simp

/-- **Noise stability of tribes has an exact block formula.**
Partition the input into $s$ blocks of $w$ fair bits each. The score is $-1$ if at least one
block is entirely true, and $+1$ otherwise. For two words, draw each pair of matching bits
independently with correlation $r\in[-1,1]$. With $p=2^{-w}$ and $a=((1+r)/4)^w$, their
mean score product is $1-4(1-p)^s+4(1-2p+a)^s$. Empty conjunctions are true; an empty
disjunction is false.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.38, p. 64, which asks to compute the noise stability of
tribes; Fact 4.10, p. 96, gives its one-word acceptance probability. The correlated block
calculation, explicit formula and boundary cases are proved here. -/
theorem noisy_tribes_correlation (s w : ℕ) (r : Set.Icc (-1 : ℝ) 1) :
    let K := fun z : Bool × Bool => if z.1=z.2 then (1+(r:ℝ))/4 else (1-r)/4
    let T := fun x : Fin s → Fin w → Bool => if ∃ i, ∀ j, x i j=true then (-1:ℝ) else 1
    let p := (1/2:ℝ)^w
    (∑ z : Fin s → Fin w → Bool × Bool, (∏ i, ∏ j, K (z i j))*
      (T (fun i j => (z i j).1)*T (fun i j => (z i j).2))) =
        1-4*(1-p)^s+4*(1-2*p+((1+(r:ℝ))/4)^w)^s := by
  classical
  intro K T p; let a := ((1+(r:ℝ))/4)^w
  let u := fun z : Bool × Bool => if z.1 then (1:ℝ) else 0
  let v := fun z : Bool × Bool => if z.2 then (1:ℝ) else 0
  let B := Fin w → Bool × Bool
  let W (b : B) := ∏ j,K (b j)
  let U (b : B) := ∏ j,u (b j); let V (b : B) := ∏ j,v (b j)
  have mass : (∑ b,W b)=1 := by
    have single : (∑ x,K x)=1 := by simp [K,Fintype.sum_prod_type]; ring
    simpa only [W,prod_const_one,mul_one,single,one_pow] using iid w K (fun _ => 1)
  have hu : (∑ b,W b*U b)=p := by
    rw [show (∑ b,W b*U b)=_ from iid w K u]; congr 1; simp [u,K,Fintype.sum_prod_type]; ring
  have hv : (∑ b,W b*V b)=p := by
    rw [show (∑ b,W b*V b)=_ from iid w K v]; congr 1; simp [v,K,Fintype.sum_prod_type]; ring
  have huv : (∑ b,W b*(U b*V b))=a := by
    dsimp only [U,V,W]; simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin w) (x : Bool × Bool) => K x*(u x*v x))]
    simp [a,K,u,v,Fintype.sum_prod_type,div_pow]
  let L (b : B) := 1-U b; let R (b : B) := 1-V b
  have l : (∑ b,W b*L b)=1-p := by simp only [L,mul_sub,mul_one,sum_sub_distrib,mass,hu]
  have rr : (∑ b,W b*R b)=1-p := by simp only [R,mul_sub,mul_one,sum_sub_distrib,mass,hv]
  have lr : (∑ b,W b*(L b*R b))=1-2*p+a := by
    simp_rw [show ∀ b,W b*(L b*R b)=W b-W b*U b-W b*V b+W b*(U b*V b) by intro b; dsimp [L,R]; ring]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,mass,hu,hv,huv]; ring
  have form (x : Fin s → Fin w → Bool) : T x=2*(∏ i, (1-∏ j,if x i j then (1:ℝ) else 0))-1 := by
    have col i : (∏ j,if x i j then (1:ℝ) else 0)=if ∀ j,x i j=true then 1 else 0 := by
      split_ifs with h
      · simp [h]
      · push Not at h; obtain ⟨j,hj⟩ := h; exact prod_eq_zero (mem_univ j) (by simp [hj])
    simp_rw [col]; dsimp only [T]; split_ifs with h
    · obtain ⟨i,hi⟩ := h; rw [prod_eq_zero (mem_univ i) (by simp [hi])]; norm_num
    · push Not at h; have t i : ¬∀ j,x i j=true := by simpa using h i
      norm_num [t]
  let t (z : Fin s → B) := ∏ i,W (z i); let left (z : Fin s → B) := ∏ i,L (z i)
  let right (z : Fin s → B) := ∏ i,R (z i)
  simp_rw [form]; change (∑ z,t z*((2*left z-1)*(2*right z-1)))=_
  have expand z : t z*((2*left z-1)*(2*right z-1))=
      t z-2*(t z*left z)-2*(t z*right z)+4*(t z*(left z*right z)) := by ring
  have m0 : (∑ z,t z)=1 := by simpa [t,mass] using iid s W (fun _ => 1)
  have ml : (∑ z,t z*left z)=(1-p)^s := (iid s W L).trans (congrArg (·^s) l)
  have mr : (∑ z,t z*right z)=(1-p)^s := (iid s W R).trans (congrArg (·^s) rr)
  have both : (∑ z,t z*(left z*right z))=(1-2*p+a)^s := by
    dsimp only [left,right]; simp_rw [← prod_mul_distrib]
    exact (iid s W (fun b => L b*R b)).trans (congrArg (·^s) lr)
  simp_rw [expand]; rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum,m0,ml,mr,both]; dsimp only [a]; ring

end MathlibExt.Complexity
