/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private noncomputable def third (u v m d : ℝ) := (v*(m+u*d)^3+u*(m-v*d)^3)/(u+v)

private theorem expandThird {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (unit : u * v = 1)
    (m d : ℝ) : third u v m d=m^3+3*m*d^2+(u-v)*d^3 := by
  apply (div_eq_iff (add_pos hu hv).ne').mpr
  linear_combination (u+v)*(3*m*d^2+(u-v)*d^3)*unit

/-- **One merger of two labels can reveal the weight of a hidden categorical environment.**
In a finite alphabet with known mean profile $m$, the two environments have profiles $m+ud$
and $m-vd$, selected in proportions $v:u$. The positive unknown offsets satisfy $uv=1$;
orient the unknown contrast $d$ to be positive at a named anchor. Repeated draws within a
panel are independent given its environment. The named pair covariances against the anchor
fix $d$. If at least three distinct labels have nonzero contrast, one pair of labels chosen
from these covariances suffices: the change in the probability of an anonymous triple
coincidence upon merging that pair identifies both offsets, hence both environments and
their weights. A contrast supported on two opposite equal entries instead hides the offsets
from the original triple coincidence and every pair merger. The identities apply to real
profiles without normalization or positivity constraints on the entries themselves.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies product sampling on finite spaces. The
merged triple-coincidence test for a hidden environment is derived here. -/
theorem anonymous_triple_merger_environment {I : Type*} [Fintype I]
    (m d D : I → ℝ) (o : I) (pos : 0 < d o) (Pos : 0 < D o)
    (u v U V : ℝ) (hu : 0 < u) (hv : 0 < v) (hU : 0 < U) (hV : 0 < V)
    (uv : u * v = 1) (UV : U * V = 1) (pairs : ∀ i, d o * d i = D o * D i) :
    let cube := fun u v m d : ℝ => (v*(m+u*d)^3+u*(m-v*d)^3)/(u+v)
    let total := fun u v (d : I → ℝ) => ∑ i,cube u v (m i) (d i)
    let gain := fun u v (d : I → ℝ) i j => cube u v (m i+m j) (d i+d j)-
      cube u v (m i) (d i)-cube u v (m j) (d j)
    D=d ∧ (∀ i j k,i≠j → j≠k → i≠k → d i≠0 → d j≠0 → d k≠0 →
      ∃ a b,a∈[i,j,k] ∧ b∈[i,j,k] ∧ a≠b ∧ d a*d b*(d a+d b)≠0 ∧
        (gain u v d a b=gain U V D a b ↔ u=U ∧ v=V)) ∧
      (∀ a b,a≠b → d b= -d a → (∀ i,i≠a → i≠b → d i=0) →
        total u v d=total U V D ∧ ∀ i j,i≠j → gain u v d i j=gain U V D i j) := by
  classical
  intro cube total gain
  have E (x y : ℝ) : cube u v x y=x^3+3*x*y^2+(u-v)*y^3 := expandThird hu hv uv x y
  have F (x y : ℝ) : cube U V x y=x^3+3*x*y^2+(U-V)*y^3 := expandThird hU hV UV x y
  have anchor : d o=D o := by nlinarith only [pairs o,pos,Pos]
  have same : D=d := funext fun i =>
    mul_left_cancel₀ Pos.ne' (by simpa only [anchor] using (pairs i).symm)
  subst D
  have gap i j : gain u v d i j-gain U V d i j=
      3*((u-v)-(U-V))*(d i*d j*(d i+d j)) := by
    dsimp only [gain]
    simp only [E,F]; ring
  have offset (eq : u-v=U-V) : u=U ∧ v=V := by
    have z : (u-U)*(u+V)=0 := by linear_combination u*eq+uv-UV
    have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (add_pos hu hV).ne')
    exact ⟨e,by linarith only [eq,e]⟩
  refine ⟨rfl,?_,?_⟩
  · intro i j k ij jk ik ni nj nk
    have choose a b (ma : a∈[i,j,k]) (mb : b∈[i,j,k]) (ab : a≠b)
        (sa : d a≠0) (sb : d b≠0) (ss : d a+d b≠0) :
        ∃ a b,a∈[i,j,k] ∧ b∈[i,j,k] ∧ a≠b ∧ d a*d b*(d a+d b)≠0 ∧
          (gain u v d a b=gain U V d a b ↔ u=U ∧ v=V) := by
      have nz := mul_ne_zero (mul_ne_zero sa sb) ss
      refine ⟨a,b,ma,mb,ab,nz,?_,?_⟩
      · intro e; have g := gap a b; rw [e,sub_self] at g
        exact offset (by rcases mul_eq_zero.mp g.symm with h|h
                         · linarith only [h]
                         · exact (nz h).elim)
      · rintro ⟨rfl,rfl⟩; rfl
    by_cases h : d i+d j=0
    · by_cases e : d j+d k=0
      · exact choose i k (by simp) (by simp) ik ni nk (by intro z; exact ni (by linarith))
      · exact choose j k (by simp) (by simp) jk nj nk e
    · exact choose i j (by simp) (by simp) ij ni nj h
  · intro a b ab opp null
    have one (i : I) : d i^3=(if i=a then d a^3 else 0)+(if i=b then d b^3 else 0) := by
      by_cases ea : i=a
      · subst i; simp [ab]
      · by_cases eb : i=b
        · subst i; simp [Ne.symm ab]
        · simp [ea,eb,null i ea eb]
    have zero : (∑ i,d i^3)=0 := by
      calc
        _ = ∑ i,((if i=a then d a^3 else 0)+(if i=b then d b^3 else 0)) :=
          sum_congr rfl fun i _ => one i
        _ = 0 := by simp [sum_add_distrib,opp]; ring
    constructor
    · dsimp only [total]; simp only [E,F,
        sum_add_distrib,←mul_sum,zero,mul_zero,add_zero]
    · intro i j ij; apply sub_eq_zero.mp; rw [gap]
      by_cases zi : d i=0
      · rw [zi,zero_mul,zero_mul,mul_zero]
      by_cases zj : d j=0
      · rw [zj,mul_zero,zero_mul,mul_zero]
      have mem (k : I) (n : d k≠0) : k=a ∨ k=b := by
        by_contra! miss; exact n (null k miss.1 miss.2)
      obtain (ia|ib) := mem i zi <;> obtain (ja|jb) := mem j zj
      · exact (ij (ia.trans ja.symm)).elim
      · rw [ia,jb,opp,add_neg_cancel,mul_zero,mul_zero]
      · rw [ib,ja,opp,neg_add_cancel,mul_zero,mul_zero]
      · exact (ij (ib.trans jb.symm)).elim

end MathlibExt.Probability
