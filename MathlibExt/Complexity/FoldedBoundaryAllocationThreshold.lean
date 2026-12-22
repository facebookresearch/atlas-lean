/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial

private theorem flipLinear (a b : ℝ) : reflect 1 (C a+C b*X)=C b+C a*X := by
  have flip : reflect 1 (X : ℝ[X])=1 := by
    have e := reflect_reflect (N:=1) (p:=(1:ℝ[X])); rw [reflect_one,pow_one] at e; exact e
  rw [reflect_add,reflect_C,reflect_C_mul,flip,pow_one,mul_one,add_comm]

private theorem flipPowers (a b : ℝ) (n : ℕ) :
    reflect n ((C a+C b*X)^n)=(C b+C a*X)^n := by
  have deg : (C a+C b*X : ℝ[X]).natDegree≤1 := by compute_degree
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [pow_succ,pow_succ (C b+C a*X),reflect_mul _ _ _ deg,ih,flipLinear]
    exact (natDegree_pow_le ..).trans (by simpa using Nat.mul_le_mul_left n deg)

/-- **The number of calibrated ticks needed to undo an unnamed boundary split is exact.**
An unknown law allocates $m$ boundary ticks between two phases, with no independence assumed
among these ticks. Independently, each of $n$ calibrated ticks enters the first phase with
known odds $r$ against the second, where $0<r<1$. Record the two totals without their order.
If $n\ge m$, one such folded histogram determines the whole original, oriented allocation.
For every $m=n+1+k$, two strictly positive alternative laws coincide after folding: each
allocates $n$ ticks at reciprocal odds and $k$ ticks fairly, but one further tick has odds two
in one law and one half in the other. The coefficient tables below are unnormalized, with
equal total weight in each comparison. The identification implication even permits signed
real coefficient tables of degree at most $m$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The folded two-phase allocation threshold and its witnesses are derived here. -/
theorem folded_boundary_allocation_threshold (r : ℝ) (pr : 0 < r) (r1 : r < 1) (n : ℕ) :
    let G : ℝ[X] := (1+C r*X)^n; let J : ℝ[X] := (C r+X)^n
    let fold := fun m (p : ℝ[X]) => G*p+J*reflect m p
    (∀ m : ℕ,m≤n → ∀ p q : ℝ[X],p.natDegree≤m → q.natDegree≤m → p.eval 1=q.eval 1 →
      (fold m p=fold m q ↔ p=q)) ∧
      ∀ k : ℕ,let z : ℝ[X] := (1+X)^k
        let p := J*z*(2+X); let q := J*z*(1+2*X)
        p≠q ∧ p.eval 1=q.eval 1 ∧ fold (n+k+1) p=fold (n+k+1) q := by
  intro G J fold
  have cop : IsCoprime J G := by
    apply IsCoprime.pow
    have nz : 1-r^2≠0 := by nlinarith only [mul_pos (sub_pos.mpr r1) (show 0<1+r by linarith)]
    refine ⟨C (-r/(1-r^2)),C (1/(1-r^2)),?_⟩
    have z : (-r/(1-r^2))*r+1/(1-r^2)=1 := by field_simp [nz]; ring
    have e : (-r/(1-r^2))+(1/(1-r^2))*r=0 := by ring
    have zz := congrArg (C : ℝ → ℝ[X]) z; have ee := congrArg (C : ℝ → ℝ[X]) e
    simp only [map_add,map_mul,map_one,map_zero] at zz ee; linear_combination zz+X*ee
  have J0 : J.eval 1≠0 := by
    dsimp only [J]; simp [eval_add,eval_pow,ne_of_gt (add_pos pr zero_lt_one)]
  have degJ : J.natDegree=n := by dsimp only [J]; rw [add_comm]; exact natDegree_pow_X_add_C ..
  constructor
  · intro m mn p q dp dq mass; constructor
    · intro obs; let D := p-q
      have e : G*D=J*(-reflect m D) := by
        dsimp only [D]; rw [reflect_sub]; dsimp only [fold] at obs; linear_combination obs
      obtain ⟨v,vdef⟩ := cop.dvd_of_dvd_mul_left (show J ∣ G*D from ⟨_,e⟩)
      by_cases dv : D=0
      · exact sub_eq_zero.mp dv
      have vv : v≠0 := by intro v0; rw [v0,mul_zero] at vdef; exact dv vdef
      have jj : J≠0 := by intro j0; rw [j0,zero_mul] at vdef; exact dv vdef
      have deg : D.natDegree≤n := (natDegree_sub_le p q).trans ((max_le dp dq).trans mn)
      rw [vdef,natDegree_mul jj vv,degJ] at deg
      have c := eq_C_of_natDegree_eq_zero (show v.natDegree=0 by omega)
      have at1 := congrArg (eval (1:ℝ)) vdef; change (p-q).eval 1=_ at at1
      rw [eval_sub,mass,sub_self,eval_mul,c,eval_C] at at1
      have z := (mul_eq_zero.mp at1.symm).resolve_left J0
      exact (vv (c.trans (by rw [z,map_zero]))).elim
    · rintro rfl; rfl
  · intro k z p q
    have zj : (reflect n J)=G := by simpa [J,G] using flipPowers r 1 n
    have zz : reflect k z=z := by simpa [z] using flipPowers 1 1 k
    have dz : z.natDegree≤k := by dsimp only [z]; rw [add_comm]; simp
    have dm : (J*z).natDegree≤n+k := natDegree_mul_le.trans (Nat.add_le_add degJ.le dz)
    have flip (a b : ℝ) : reflect (n+k+1) (J*z*(C a+C b*X))=G*z*(C b+C a*X) := by
      rw [reflect_mul _ _ dm (by compute_degree),reflect_mul _ _ degJ.le dz,zj,zz,flipLinear]
    refine ⟨?_,?_,?_⟩
    · intro same; have e := congrArg (eval (0:ℝ)) same
      dsimp only [p,q,J,z] at e; simp [eval_mul,eval_add,eval_pow] at e
      nlinarith only [e,pow_pos pr n]
    · dsimp only [p,q]; norm_num
    · have a := flip 2 1; have b := flip 1 2
      simp only [map_ofNat,map_one,one_mul] at a b
      dsimp only [p,q,fold]; rw [a,b]; ring

end MathlibExt.Probability
