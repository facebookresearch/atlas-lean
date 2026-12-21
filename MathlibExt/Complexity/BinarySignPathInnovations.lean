/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Matrix
open scoped BigOperators

/-- **Independent flips of a binary sign give orthogonal innovations and a factored determinant.**
For $n\ge0$, $q_0=0$ and $|q_i|\le1$, the weights $p(s)=\prod_{i=0}^n((1+q_is_i)/2)$ on
$s\in\{-1,1\}^{n+1}$ are nonnegative and sum to one. Under these weights let
$X_i=\prod_{t=0}^is_t$. All $X_i$ have mean zero, and for $i\le j$ the correlation of $X_i$
and $X_j$ is $\prod_{i<t\le j}q_t$. The residual $X_{k+1}-q_{k+1}X_k$ is orthogonal to every
$X_j$ with $j\le k$ and has second moment $1-q_{k+1}^2$. The determinant of the correlation
matrix is $\prod_{k=1}^n(1-q_k^2)$, including when an edge is deterministic.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.56, p. 66, considers broadcasts of a uniform sign through
noisy copies. The sequential flip path with independent heterogeneous edge increments, its full
correlation matrix, the diagonal covariance of its one-step prediction errors and the product
formula for its determinant are proved here. -/
theorem binary_sign_path_innovations {n : ℕ} (q : Fin (n + 1) → ℝ) (fair : q 0 = 0)
    (bound : ∀ i, |q i| ≤ 1) :
    let p := fun z : BoolCube (n+1) => ∏ i,(1+q i*cubeVal (z i))/2
    let E := fun (f : BoolCube (n+1) → ℝ) => ∑ z,p z*f z
    let X := fun i : Fin (n+1) => cubeChi (n+1) (Iic i)
    let R : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j => E (fun z => X i z*X j z)
    let err := fun (k : Fin n) z => X k.succ z-q k.succ*X k.castSucc z
    (∀ z,0≤p z) ∧ (∑ z,p z)=1 ∧ (∀ i,E (X i)=0) ∧
      (∀ i j,i≤j → R i j=∏ t∈Ioc i j,q t) ∧
      (∀ k : Fin n,(∀ j,j≤k.castSucc → E (fun z => err k z*X j z)=0) ∧
        E (fun z => err k z^2)=1-q k.succ^2) ∧ R.det=∏ k : Fin n,(1-q k.succ^2) := by
  classical
  intro p E X R err
  have moment S : E (cubeChi (n+1) S)=∏ i∈S,q i := by
    have chi z : cubeChi (n+1) S z=∏ i,if i∈S then cubeVal (z i) else 1 := by simp [cubeChi]
    dsimp only [E,p]; simp_rw [chi,←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i (b : Bool) =>
      ((1+q i*cubeVal b)/2)*(if i∈S then cubeVal b else 1))]
    have bit i : (∑ b : Bool,((1+q i*cubeVal b)/2)*(if i∈S then cubeVal b else 1))=
        if i∈S then q i else 1 := by by_cases h : i∈S <;> simp [h] <;> ring
    simp_rw [bit]; simp
  have joint i j (ij : i≤j) : R i j=∏ t∈Ioc i j,q t := by
    have rep z : X i z*X j z=cubeChi (n+1) (Ioc i j) z := by
      have dis : Disjoint (Iic i) (Ioc i j) :=
        disjoint_left.mpr (fun u h m => (mem_Ioc.mp m).1.not_ge (mem_Iic.mp h))
      have fac : X j z=X i z*cubeChi (n+1) (Ioc i j) z := by
        dsimp only [X,cubeChi]; rw [←prod_union dis,Iic_union_Ioc_eq_Iic ij]
      rw [fac,←mul_assoc,show X i z*X i z=1 from cubeChi_mul_self ..,one_mul]
    dsimp only [R]; simp_rw [rep]; exact moment _
  have rs i j : R i j=R j i := by dsimp only [R]; simp_rw [mul_comm (X i _) (X j _)]
  have diag i : R i i=1 := by rw [joint i i le_rfl]; simp
  have advance (k : Fin n) j (le : j≤k.castSucc) : R k.succ j=q k.succ*R k.castSucc j := by
    rw [rs k.succ j,rs k.castSucc j,joint _ _ (le.trans (Fin.castSucc_le_succ k)),joint _ _ le]
    have eq : Ioc j k.succ=insert k.succ (Ioc j k.castSucc) := by
      ext t; simp only [mem_Ioc,mem_insert,Fin.le_def,Fin.lt_def,Fin.val_succ,Fin.val_castSucc] at *
      constructor
      · rintro ⟨l,r⟩; by_cases h : t.val=k.val+1
        · exact Or.inl (Fin.ext h)
        · exact Or.inr ⟨l,by omega⟩
      · rintro (rfl|⟨l,r⟩) <;> constructor <;> simp_all; omega
    rw [eq,prod_insert (by simp)]
  have er (k : Fin n) j (le : j≤k.castSucc) : E (fun z => err k z*X j z)=0 := by
    have eq z : p z*(err k z*X j z)=p z*(X k.succ z*X j z)-
        q k.succ*(p z*(X k.castSucc z*X j z)) := by
      dsimp only [err]; ring
    dsimp only [E]; simp_rw [eq,sum_sub_distrib,←mul_sum]; exact sub_eq_zero.mpr (advance k j le)
  have var (k : Fin n) : E (fun z => err k z^2)=1-q k.succ^2 := by
    have eq z : p z*err k z^2=p z*(X k.succ z*X k.succ z)-
        2*q k.succ*(p z*(X k.succ z*X k.castSucc z))+
        q k.succ^2*(p z*(X k.castSucc z*X k.castSucc z)) := by dsimp only [err]; ring
    dsimp only [E]; simp_rw [eq,sum_add_distrib,sum_sub_distrib,←mul_sum]
    change R _ _-2*q k.succ*R k.succ k.castSucc+q k.succ^2*R k.castSucc k.castSucc=_
    rw [diag,advance k _ le_rfl,diag]; ring
  refine ⟨?_,?_,?_,joint,fun k => ⟨er k,var k⟩,?_⟩
  · intro z; apply prod_nonneg; intro i _; cases e : z i <;> simp <;>
      linarith only [(abs_le.mp (bound i)).1,(abs_le.mp (bound i)).2]
  · simpa [E] using moment ∅
  · intro i; rw [show E (X i)=_ from moment (Iic i)]
    exact prod_eq_zero (mem_Iic.mpr (Fin.zero_le i)) fair
  · let D : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := fun i j =>
      (if j=i then 1 else 0)-Fin.cases 0 (fun k => if j=k.castSucc then q k.succ else 0) i
    have dlow : D.IsLowerTriangular := by
      intro i j h; change i < j at h; induction i using Fin.cases with
      | zero => simp [D,ne_of_gt h]
      | succ i => simp [D,ne_of_gt h,(i.castSucc_lt_succ.trans h).ne']
    have dd i : D i i=1 := by
      induction i using Fin.cases with
      | zero => simp [D]
      | succ k => simp [D,k.castSucc_lt_succ.ne']
    have mul0 j : (D*R) 0 j=R 0 j := by rw [Matrix.mul_apply]; simp [D,ite_mul]
    have muls (k : Fin n) j : (D*R) k.succ j=R k.succ j-q k.succ*R k.castSucc j := by
      rw [Matrix.mul_apply]; simp [D,sub_mul,sum_sub_distrib,ite_mul]
    have upper : (D*R).IsUpperTriangular := by
      intro i j h; change j < i at h; induction i using Fin.cases with
      | zero => exact (Fin.not_lt_zero j h).elim
      | succ i => rw [muls,advance i j (Fin.le_castSucc_iff.mpr h),sub_self]
    have ddet : D.det=1 := by rw [D.det_of_isLowerTriangular dlow]; simp [dd]
    have v := det_of_isUpperTriangular upper
    rw [det_mul,ddet,one_mul,Fin.prod_univ_succ,mul0,diag,one_mul] at v
    rw [v]; apply prod_congr rfl; intro k _
    rw [muls,diag,rs k.castSucc k.succ,advance k _ le_rfl,diag]; ring

end BooleanCube
