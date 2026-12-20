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

/-- **A parity observation induces an explicit conditional covariance between two bits.**
Independently sample signs: two distinguished nonconstant bits with means $a,b$, $|a|<1$,
$|b|<1$, and $n$ further bits with means $m_i\in[-1,1]$. Put $R=\prod_i m_i$ and fix a parity
$e\in\{-1,1\}$. The event that the product of all signs equals $e$ has probability
$(1+eabR)/2>0$. Conditioned on it, the covariance of the two distinguished signs is
$eR(1-a^2)(1-b^2)/(1+eabR)^2$, and their conditional joint law is the product of its marginals
exactly when $m_i=0$ for some $i$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.2, p. 23, defines parity characters as products of
coordinate signs. The conditional pair covariance and independence criterion after observing the
total parity of independent biased signs are proved here. -/
theorem parity_conditioned_bit_covariance {n : ℕ} (m : Fin n → ℝ) (a b : ℝ) (e : Bool)
    (hm : ∀ i, |m i| ≤ 1) (ha : |a| < 1) (hb : |b| < 1) :
    let R := ∏ i,m i
    let w := fun (v : ℝ) (s : Bool) => (1+v*cubeVal s)/2
    let P := fun x : BoolCube n => ∏ i,w (m i) (x i)
    let joint := fun u v : Bool =>
      w a u*w b v*∑ x,P x*(if cubeVal u*cubeVal v*cubeChi n univ x=cubeVal e then 1 else 0)
    let Z := ∑ u,∑ v,joint u v
    let J := fun u v => joint u v/Z
    let A := fun u => ∑ v,J u v
    let B := fun v => ∑ u,J u v
    let cov := (∑ u,∑ v,J u v*cubeVal u*cubeVal v)-(∑ u,A u*cubeVal u)*(∑ v,B v*cubeVal v)
    0<Z ∧ Z=(1+cubeVal e*a*b*R)/2 ∧
      cov=cubeVal e*R*(1-a^2)*(1-b^2)/(1+cubeVal e*a*b*R)^2 ∧
      ((∀ u v,J u v=A u*B v) ↔ ∃ i,m i=0) := by
  classical
  intro R w P joint Z J A B cov
  have one i : (∑ s,w (m i) s)=1 := by simp [w]; ring
  have mean i : (∑ s,w (m i) s*cubeVal s)=m i := by simp [w]; ring
  have norm : (∑ x,P x)=1 := by dsimp only [P]; rw [←Fintype.prod_sum]; simp_rw [one]; simp
  have moment : (∑ x,P x*cubeChi n univ x)=R := by
    dsimp only [P,cubeChi]; simp_rw [←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i (s : Bool) => w (m i) s*cubeVal s)]; simp_rw [mean]; rfl
  have form u v : joint u v=w a u*w b v*(1+cubeVal e*cubeVal u*cubeVal v*R)/2 := by
    have bit x : (if cubeVal u*cubeVal v*cubeChi n univ x=cubeVal e then (1:ℝ) else 0)=
        (1+cubeVal e*cubeVal u*cubeVal v*cubeChi n univ x)/2 := by
      have sign := cubeChi_mul_self n univ x
      rcases mul_self_eq_one_iff.mp sign with h|h <;> cases e <;> cases u <;> cases v <;>
        norm_num [h]
    dsimp only [joint]; simp only [bit,←mul_div_assoc,mul_add,mul_one,←sum_div,sum_add_distrib,norm]
    have pull : (∑ x,P x*(cubeVal e*cubeVal u*cubeVal v*cubeChi n univ x))=
        cubeVal e*cubeVal u*cubeVal v*R := by
      rw [←moment,mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [pull]
  have total : Z=(1+cubeVal e*a*b*R)/2 := by
    dsimp only [Z]; simp only [Fintype.sum_bool,form,w,cubeVal_false,cubeVal_true]; ring
  have rle : |R|≤1 := by
    dsimp only [R]; rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hm i)
  have abslt : |cubeVal e*a*b*R|<1 := by
    simp only [abs_mul,abs_cubeVal,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_right rle (mul_nonneg (abs_nonneg a) (abs_nonneg b)),
      mul_lt_mul_of_pos_left hb (show 0<1 by norm_num : 0<(1:ℝ)),
      mul_le_mul_of_nonneg_right ha.le (abs_nonneg b)]
  have pos : 0<1+cubeVal e*a*b*R := by linarith only [(abs_lt.mp abslt).1]
  have tab u v : J u v=(w a u*w b v*(1+cubeVal e*cubeVal u*cubeVal v*R))/(1+cubeVal e*a*b*R) := by
    dsimp only [J]; rw [form,total,div_div_div_cancel_right₀ (by norm_num : (2:ℝ)≠0)]
  have defCov : cov=cubeVal e*R*(1-a^2)*(1-b^2)/(1+cubeVal e*a*b*R)^2 := by
    dsimp only [cov,A,B]; simp only [Fintype.sum_bool,tab,w,cubeVal_false,cubeVal_true]
    field_simp [pos.ne']; cases e <;> norm_num at * <;> ring
  refine ⟨total ▸ half_pos pos,total,defCov,⟨?_,?_⟩⟩
  · intro independent
    have z : cov=0 := by
      dsimp only [cov]; simp only [independent,Fintype.sum_bool]; ring
    rw [defCov,div_eq_zero_iff] at z
    have sqLess (v : ℝ) (bound : |v|<1) : 0<1-v^2 := by
      nlinarith only [mul_pos (sub_pos.mpr (abs_lt.mp bound).2)
        (by linarith only [(abs_lt.mp bound).1] : 0<1+v)]
    have rz : R=0 := by
      rcases z with z|z
      · have t := (mul_eq_zero.mp z).resolve_right (sqLess b hb).ne'
        have ex := (mul_eq_zero.mp t).resolve_right (sqLess a ha).ne'
        exact (mul_eq_zero.mp ex).resolve_left (by cases e <;> norm_num)
      · exact False.elim ((pow_ne_zero 2 pos.ne') z)
    simpa [R,prod_eq_zero_iff] using rz
  · rintro ⟨i,mi⟩; have rz : R=0 := prod_eq_zero (mem_univ i) mi
    intro u v; dsimp only [A,B]
    simp only [Fintype.sum_bool,tab,rz,mul_zero,add_zero,div_one,mul_one,
      w,cubeVal_true,cubeVal_false]; ring

end BooleanCube
