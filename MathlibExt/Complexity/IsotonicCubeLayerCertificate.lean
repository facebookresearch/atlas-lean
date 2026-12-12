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

private theorem firstSlope (l q : ℝ) (hq : 0 ≤ q)
    (h : ∀ t : ℝ,0<t → t≤1 → 0≤t*(2*l+t*q)) : 0≤l := by
  by_contra! neg
  let t := min 1 (-l/(q+1))
  have qp : 0<q+1 := by linarith
  have tp : 0<t := lt_min one_pos (div_pos (neg_pos.mpr neg) qp)
  have le := (le_div_iff₀ qp).mp (min_le_right 1 (-l/(q+1)))
  have v := nonneg_of_mul_nonneg_right (h t tp (min_le_left ..)) tp
  change t*(q+1)≤ -l at le; linarith only [le,v,neg,tp]

/-- **Residual sums on upper Hamming layers certify monotone least-squares fits.**
Fit a real cube table by a free constant plus nonnegative increments at the successive
Hamming weights. Use total squared loss and residual equal to fit minus observation. A fit
is optimal exactly when the total residual is zero, the residual sum over each upper tail
is nonnegative, and that sum is zero at every positive increment. For such a fit, excess
loss bounds from above the total squared change in fitted values.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.3(a), p. 61, asks about symmetric monotone signs as
equal-weight thresholds. The least-squares optimality certificate for real monotone layer fits
to an arbitrary cube table, including tail residuals at every strict layer jump, is proved here. -/
theorem isotonic_cube_layer_certificate {n : ℕ} (y : BoolCube n → ℝ) (b : ℝ) (d : Fin n → ℝ)
    (hd : ∀ i, 0 ≤ d i) :
    let H := fun (i : Fin n) (x : BoolCube n) =>
      if i.val < (univ.filter fun j => x j).card then (1:ℝ) else 0
    let F := fun (a : ℝ) (w : Fin n → ℝ) x => a+∑ i,w i*H i x
    let J := fun a w => ∑ x,(F a w x-y x)^2
    let M := ∑ x,(F b d x-y x)
    let T := fun i => ∑ x,(F b d x-y x)*H i x
    let ok := M=0 ∧ (∀ i,0≤T i) ∧ ∀ i,d i>0 → T i=0
    ((∀ a w,(∀ i,0≤w i) → J b d≤J a w) ↔ ok) ∧
      (ok → ∀ a w,(∀ i,0≤w i) → (∑ x,(F a w x-F b d x)^2)≤J a w-J b d) := by
  classical
  intro H F J M T ok
  have lin s k : (∑ x,(F b d x-y x)*F s k x)=s*M+∑ i,k i*T i := by
    have e x : (F b d x-y x)*F s k x=s*(F b d x-y x)+∑ i,k i*((F b d x-y x)*H i x) := by
      dsimp only [F]; rw [mul_add,mul_sum,mul_comm _ s]; congr 1
      apply sum_congr rfl; intro i _; ring
    simp_rw [e,sum_add_distrib]; rw [sum_comm (f := fun x i => k i*((F b d x-y x)*H i x))]
    simp_rw [←mul_sum]; rfl
  have changeF s k t x : F (b+t*s) (fun i => d i+t*k i) x=F b d x+t*F s k x := by
    dsimp only [F]; simp_rw [add_mul,sum_add_distrib,mul_assoc t,←mul_sum]; ring
  have move s k t : J (b+t*s) (fun i => d i+t*k i)-J b d=
      t*(2*(s*M+∑ i,k i*T i)+t*∑ x,F s k x^2) := by
    dsimp only [J]; rw [←sum_sub_distrib,←lin s k]; simp_rw [changeF, mul_add, mul_sum]
    rw [←sum_add_distrib]; apply sum_congr rfl; intro x _; ring
  have suff (cert : ok) a w (hw : ∀ i,0≤w i) : (∑ x,(F a w x-F b d x)^2)≤J a w-J b d := by
    obtain ⟨mz,tn,act⟩ := cert
    let k := fun i => w i-d i
    have rep : (fun i => d i+1*k i)=w := by funext i; dsimp only [k]; ring
    have aeq : b+1*(a-b)=a := by ring
    have fe x : F a w x-F b d x=F (a-b) k x := by
      have z := changeF (a-b) k 1 x; rw [aeq,rep,one_mul] at z; linarith
    have t := move (a-b) k 1; rw [aeq,rep,mz,mul_zero,zero_add,one_mul,one_mul] at t
    have cell i : 0≤k i*T i := by
      by_cases d0 : d i=0
      · dsimp only [k]; rw [d0,sub_zero]; exact mul_nonneg (hw _) (tn _)
      · rw [act i (lt_of_le_of_ne (hd _) (Ne.symm d0)),mul_zero]
    simp_rw [fe]; linarith only [t,sum_nonneg (s := univ) (fun i _ => cell i)]
  refine ⟨⟨?_,fun c a w hw => by
    linarith only [suff c a w hw,
      sum_nonneg (s := univ) (fun x _ => sq_nonneg (F a w x-F b d x))]⟩,suff⟩
  intro best
  have dir (s : ℝ) (k : Fin n → ℝ) (allow : ∀ t : ℝ,0<t → t≤1 → ∀ i,0≤d i+t*k i) :
      0≤s*M+∑ i,k i*T i := by
    apply firstSlope _ (∑ x,F s k x^2) (sum_nonneg fun _ _ => sq_nonneg _)
    intro t ht hu; rw [←move]; exact sub_nonneg.mpr (best _ _ (allow t ht hu))
  have constant s := dir s (fun _ => 0) (fun _ _ _ i => by simpa using hd i)
  have m1 := constant 1; have m2 := constant (-1)
  simp only [zero_mul,sum_const_zero,add_zero,one_mul,neg_one_mul] at m1 m2
  have mz : M=0 := by linarith only [m1,m2]
  have step i (v : ℝ) (allow : ∀ t : ℝ,0<t → t≤1 → 0≤d i+t*v) : 0≤v*T i := by
    have z := dir 0 (fun j => if j=i then v else 0) (fun t ht hu j => by
      by_cases e : j=i
      · simpa [e] using allow t ht hu
      · simpa [e] using hd j)
    simpa [ite_mul] using z
  have nonneg i : 0≤T i := by simpa using step i 1 (fun t h _ => by linarith only [hd i,h])
  refine ⟨mz,nonneg,?_⟩; intro i hi
  have s := step i (-d i) (fun t _ cap => by nlinarith only [mul_le_mul_of_nonneg_right cap hi.le])
  by_contra! ne
  have p := mul_neg_of_neg_of_pos (neg_neg_of_pos hi) (lt_of_le_of_ne (nonneg i) (Ne.symm ne))
  linarith only [s,p]

end BooleanCube
