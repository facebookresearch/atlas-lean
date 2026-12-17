/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

/-- **Products of Hermite scores split into lower orders with explicit contraction counts.**
Write $R(q)=Xq-q'$ on integer-coefficient polynomials. In $f R^n(g)$, the term in which
$k$ derivatives land on $f$ is $R^{n-k}(f^{(k)}g)$ with multiplicity $\binom nk$.
For the probabilists' Hermite polynomials $H_m H_n$ this gives terms of order $m+n-2k$
weighted by $\binom nk$ times the falling factorial of $m$ of length $k$; terms with $k>m$
have coefficient zero. Order zero and constant test polynomials are included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.9, p. 370, asks for the Gaussian derivative representation
of the probabilists’ Hermite polynomials. The product expansion through iterated raising is
proved here. -/
theorem hermite_raising_product_expansion (n : ℕ) :
    let R := fun f : ℤ[X] => X*f-derivative f
    (∀ f g : ℤ[X], f*R^[n] g=∑ k∈range (n+1),
      C (n.choose k:ℤ)*R^[n-k] ((derivative^[k] f)*g)) ∧
    ∀ m : ℕ,hermite m*hermite n=∑ k∈range (n+1),
      C ((n.choose k*m.descFactorial k:ℕ):ℤ)*hermite (n-k+(m-k)) := by
  classical
  intro R
  have add f g : R (f+g)=R f+R g := by dsimp only [R]; rw [map_add]; ring
  have scalar (c : ℤ) (f : ℤ[X]) : R (C c*f)=C c*R f := by simp [R,derivative_mul]; ring
  have sums (s : Finset ℕ) (f : ℕ → ℤ[X]) : R (∑ k∈s,f k)=∑ k∈s,R (f k) := by
    induction s using Finset.cons_induction with
    | empty => simp [R]
    | cons i s hi ih => rw [sum_cons,sum_cons,add,ih]
  have commute (f g : ℤ[X]) : f*R g=R (f*g)+derivative f*g := by
    dsimp only [R]; rw [derivative_mul]; ring
  let T := fun (f g : ℤ[X]) (n k : ℕ) => R^[n-k] ((derivative^[k] f)*g)
  have expansion (r : ℕ) (f g : ℤ[X]) : f*R^[r] g=∑ k∈range (r+1),C (r.choose k:ℤ)*T f g r k := by
    induction r generalizing f with
    | zero => simp [T]
    | succ r ih =>
      rw [Function.iterate_succ_apply',commute,ih f,ih (derivative f),sums]
      simp_rw [scalar]
      have raise k (hk : k∈range (r+1)) : R (T f g r k)=T f g (r+1) k := by
        dsimp only [T]; rw [show r+1-k=(r-k)+1 by have := mem_range.mp hk; omega,
          Function.iterate_succ_apply']
      have next k : T (derivative f) g r k=T f g (r+1) (k+1) := by
        simp [T,Function.iterate_succ_apply]
      rw [sum_congr rfl (fun k hk => congrArg (C (r.choose k:ℤ)*·) (raise k hk))]; simp_rw [next]
      let t := T f g (r+1)
      have edge := sum_range_succ' (fun k => C (r.choose k:ℤ)*t k) (r+1)
      rw [sum_range_succ] at edge
      simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r),Nat.cast_zero,map_zero,
        zero_mul,add_zero,Nat.choose_zero_right,Nat.cast_one,map_one,one_mul] at edge
      rw [sum_range_succ' (fun k => C ((r+1).choose k:ℤ)*t k)]
      simp_rw [Nat.choose_succ_succ',Nat.cast_add,map_add,add_mul,sum_add_distrib]
      simp only [Nat.choose_zero_right,Nat.cast_one,map_one,one_mul]
      change _=(∑ k∈range (r+1),C (r.choose k:ℤ)*t (k+1))+
        (∑ k∈range (r+1),C (r.choose (k+1):ℤ)*t (k+1))+t 0
      linear_combination edge
  have raised m : R (hermite m)=hermite (m+1) := (hermite_succ m).symm
  have lower m : derivative (hermite (m+1))=C ((m+1:ℕ):ℤ)*hermite m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have id (f : ℤ[X]) : derivative (R f)=f+R (derivative f) := by
        dsimp only [R]; simp [derivative_mul]; ring
      rw [←raised (m+1),id,ih,scalar,raised]
      simp only [Nat.cast_add,Nat.cast_one,map_add,map_one]; ring
  have derivs (k m : ℕ) : derivative^[k] (hermite m)=C (m.descFactorial k:ℤ)*hermite (m-k) := by
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,derivative_mul,derivative_C,zero_mul,zero_add]
      by_cases h : k<m
      · let j := m-(k+1); have e : m-k=j+1 := by dsimp only [j]; omega
        rw [e,lower,Nat.descFactorial_succ]; push_cast
        rw [←mul_assoc]; congr 1; rw [←map_mul]; congr 1; rw [e,Nat.cast_add_one]; ring
      · rw [show m-k=0 by omega,hermite_zero,derivative_C,mul_zero,
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,map_zero,zero_mul]
  have iterate r m (c : ℤ) : R^[r] (C c*hermite m)=C c*hermite (r+m) := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply',ih,scalar,raised]; congr 2; omega
  refine ⟨expansion n,?_⟩; intro m
  have e := expansion n (hermite m) 1; rw [←hermite_eq_iterate] at e; rw [e]
  apply sum_congr rfl; intro k _
  dsimp only [T]; rw [derivs,mul_one,iterate,←mul_assoc,←map_mul,Nat.cast_mul]

end MathlibExt.Probability
