/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private def lin {m : ℕ} (a : Fin m → ℝ) (r : BoolCube m) := ∑ i,a i*cubeVal (r i)

private lemma splitMean {m : ℕ} (f : BoolCube (m + 1) → ℝ) :
    (𝔼 r,f r)=𝔼 r : BoolCube m,(f (Fin.cons false r)+f (Fin.cons true r))/2 := by
  simp only [expect_eq_sum_div_two_pow]
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.consEquiv_apply,← sum_div,sum_add_distrib]
  rw [pow_succ]; ring

private lemma linCons {m : ℕ} (a : Fin (m + 1) → ℝ) (r : BoolCube m) (b : Bool) :
    lin a (Fin.cons b r)=a 0*cubeVal b+lin (fun i => a i.succ) r := by
  dsimp only [lin]; rw [Fin.sum_univ_succ]; simp

private lemma jointMoments {m : ℕ} (a b : Fin m → ℝ) :
    let A := ∑ i,a i^2; let B := ∑ i,b i^2; let C := ∑ i,a i*b i
    (𝔼 r,lin a r*lin b r)=C ∧
      (𝔼 r,(lin a r)^2*(lin b r)^2)=A*B+2*C^2-2*∑ i,(a i*b i)^2 := by
  induction m with
  | zero => simp [lin]
  | succ m ih =>
    let a' : Fin m → ℝ := fun i => a i.succ; let b' : Fin m → ℝ := fun i => b i.succ
    have h := ih a' b'; have sa := (ih a' a').1; have sb := (ih b' b').1
    simp only [← sq] at sa sb
    dsimp only; simp only [Fin.sum_univ_succ]; constructor
    · rw [splitMean]; simp only [linCons,cubeVal]; change (𝔼 r : BoolCube m, _)=_
      have e (r : BoolCube m) : ((a 0*(-1)+lin a' r)*(b 0*(-1)+lin b' r)+
          (a 0*1+lin a' r)*(b 0*1+lin b' r))/2=a 0*b 0+lin a' r*lin b' r := by ring
      dsimp only [a',b'] at e h sa sb
      simp only [e,expect_add_distrib,Fintype.expect_const,h.1]
    · rw [splitMean]; simp only [linCons,cubeVal]
      have e (r : BoolCube m) : ((a 0*(-1)+lin a' r)^2*(b 0*(-1)+lin b' r)^2+
          (a 0*1+lin a' r)^2*(b 0*1+lin b' r)^2)/2=
          (a 0*b 0)^2+(a 0)^2*(lin b' r)^2+(b 0)^2*(lin a' r)^2+
          (4*a 0*b 0)*(lin a' r*lin b' r)+(lin a' r)^2*(lin b' r)^2 := by ring
      dsimp only [a',b'] at e h sa sb
      simp only [e,expect_add_distrib,← mul_expect,Fintype.expect_const,sa,sb,h.1,h.2]; ring

/-- **Random Walsh band energies have covariance fixed by the overlap of their frequencies.**
Enumerate the $N=2^n$ inputs and draw one independent fair truth-table sign per input.
For frequency families $A,B$, add the squared normalized Walsh coefficients in each
family. Their covariance is $2(N|A\cap B|-|A||B|)/N^3$. In particular disjoint
nonempty bands have negative covariance even though distinct coefficients are uncorrelated.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.7, p. 35, which asks about the mean and variance of one
Fourier coefficient of a uniform sign table. The exact covariance for squared-coefficient band
masses with arbitrary overlap is proved here, not attributed to the exercise. -/
theorem random_walsh_band_covariance (n : ℕ) (A B : Finset (Finset (Fin n))) :
    let N : ℝ := 2^n
    let e := Fintype.equivFin (BoolCube n)
    let c := fun (r : BoolCube (Fintype.card (BoolCube n))) S =>
      boolFourierCoeff n (fun x => cubeVal (r (e x))) S
    let W := fun r (s : Finset (Finset (Fin n))) => ∑ S∈s,(c r S)^2
    (𝔼 r,W r A*W r B)-(𝔼 r,W r A)*(𝔼 r,W r B)=2*(N*(A∩B).card-A.card*B.card)/N^3 := by
  classical
  intro N e c W
  let w S i := cubeChi n S (e.symm i)
  have linC r S : c r S=lin (w S) r/N := by
    rw [show c r S=_ from boolFourierCoeff_eq_sum_div_two_pow ..]; congr 1
    apply Eq.trans _ (e.sum_comp (fun i => w S i*cubeVal (r i)))
    apply sum_congr rfl; intro x _; simp [w,mul_comm]
  have dot S T : (∑ i,w S i*w T i)=if S=T then N else 0 := by
    dsimp only [w]; rw [e.symm.sum_comp (fun x => cubeChi n S x*cubeChi n T x)]
    exact sum_cubeChi_mul_cubeChi_eq_ite ..
  have ws S i : (w S i)^2=1 := by rw [sq]; apply cubeChi_mul_self
  have sqsum S : (∑ i,(w S i)^2)=N := by simp [ws,N]
  have unit S : (𝔼 r,(c r S)^2)=1/N := by
    simp_rw [linC,div_pow,div_eq_mul_inv,← expect_mul]
    have h := (jointMoments (w S) (w S)).1; simp only [← sq] at h; rw [h,sqsum]
    dsimp [N]; field_simp
  have pair S T : (𝔼 r,(c r S)^2*(c r T)^2)=(N^2+2*(if S=T then N^2 else 0)-2*N)/N^4 := by
    have h := (jointMoments (w S) (w T)).2
    have one : (∑ i,(w S i*w T i)^2)=N := by simp [mul_pow,ws,N]
    rw [sqsum,sqsum,dot,one] at h
    simp_rw [linC,div_pow,div_mul_div_comm,div_eq_mul_inv,← expect_mul,h]
    split_ifs <;> ring
  have avg (a : Finset (Finset (Fin n))) : (𝔼 r,W r a)=a.card/N := by
    dsimp only [W]; rw [expect_sum_comm]; simp [unit]; ring
  rw [avg,avg]; dsimp only [W]; simp_rw [sum_mul,mul_sum,expect_sum_comm,pair]
  have pp : 0<N := by dsimp [N]; positivity
  have diag : (∑ S∈A,∑ T∈B,if S=T then N^2 else 0)=((A∩B).card:ℝ)*N^2 := by
    simp only [sum_ite_eq,← sum_filter, sum_const,nsmul_eq_mul]
    congr 2
  simp_rw [← sum_div,sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp only [sum_const,nsmul_eq_mul,diag]; field_simp; ring

end BooleanCube
