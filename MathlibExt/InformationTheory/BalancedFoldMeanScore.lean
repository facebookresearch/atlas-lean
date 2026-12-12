/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **What balanced fold validation measures for a fitted mean.**
Split a fixed data table into $K\ge2$ equal, nonempty folds. In each held-out fold predict
with the mean of all other folds. The validation mean square equals the in-sample variance
plus $(2K-1)/(K-1)^2$ times the mean squared displacement of the fold means from the grand
mean. If each distinct pair has the balanced random partition's chance of sharing a fold,
the expected validation score is the in-sample variance times
$1+(2K-1)/((K-1)(N-1))$, where $N$ is the total number of observations.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (training and prediction under quadratic loss).
Proved here: the balanced-fold identity and the pairwise-randomized validation factor.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem balanced_fold_mean_score {I Ω : Type*} [Fintype I] [Fintype Ω]
    (k m : ℕ) (x : I → ℝ) (center : ∑ i, x i = 0) (p : Ω → ℝ) (norm : ∑ s, p s = 1)
    (fold : Ω → I → Fin (k + 2)) (size : ∀ s j, (∑ i, if fold s i = j then 1 else 0) = m + 1)
    (balanced : ∀ i j : I, i ≠ j → (∑ s, p s * (if fold s i = fold s j then 1 else 0)) =
      (m : ℝ) / (((k + 2 : ℕ) : ℝ) * (m + 1 : ℝ) - 1)) :
    let K : ℝ := k+2; let M : ℝ := m+1; let N := K*M
    let A := fun s j => (∑ i,if fold s i=j then x i else 0)/M
    let V := (∑ i,x i^2)/N
    let B := fun s => (∑ j,A s j^2)/K
    let C := fun s => (∑ i,(x i+A s (fold s i)/(K-1))^2)/N
    (∀ s,C s=V+(2*K-1)/(K-1)^2*B s) ∧
      (∑ s,p s*C s)=V*(1+(2*K-1)/((K-1)*(N-1))) := by
  classical
  intro K M N A V B C
  have kp : 0<K-1 := by dsimp [K]; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have mp : 0<M := by dsimp [M]; positivity
  have KK : 0<K := by linarith only [kp]
  have np := mul_pos KK mp
  have kn := Nat.cast_nonneg (α:=ℝ) k; have mn := Nat.cast_nonneg (α:=ℝ) m
  have n1 : 0<N-1 := by dsimp [N,K,M]; nlinarith only [kn,mn,mul_nonneg kn mn]
  have group (s : Ω) (f : I → ℝ) : (∑ i,f i)=∑ j,∑ i,if fold s i=j then f i else 0 := by
    rw [sum_comm]; simp
  have count s j : (∑ i : I,if fold s i=j then (1:ℝ) else 0)=M := by
    dsimp only [M]; exact_mod_cast size s j
  have sumX s j : (∑ i,if fold s i=j then x i else 0)=M*A s j := by dsimp only [A]; field_simp
  have inner s (f : Fin (k+2) → ℝ) : (∑ i,x i*f (fold s i))=∑ j,(M*A s j)*f j := by
    rw [group s (fun i => x i*f (fold s i))]; apply sum_congr rfl; intro j _
    rw [←sumX,sum_mul]; apply sum_congr rfl; intro i _; by_cases h : fold s i=j <;> simp [h]
  have inner0 s (f : Fin (k+2) → ℝ) : (∑ i,f (fold s i))=∑ j,M*f j := by
    rw [group s (fun i => f (fold s i))]; apply sum_congr rfl; intro j _
    rw [←count s j,sum_mul]; apply sum_congr rfl; intro i _; by_cases h : fold s i=j <;> simp [h]
  have single s : C s=V+(2*K-1)/(K-1)^2*B s := by
    have pt i : (x i+A s (fold s i)/(K-1))^2=x i^2+2/(K-1)*(x i*A s (fold s i))+
        (A s (fold s i))^2/(K-1)^2 := by field_simp [kp.ne']; ring
    dsimp only [C,V,B,N]; simp_rw [pt,sum_add_distrib,←mul_sum,←sum_div]
    rw [inner s (A s),inner0 s (fun j => (A s j)^2)]
    simp_rw [show ∀ j,M*A s j*A s j=M*(A s j)^2 by intro; ring,←mul_sum]; field_simp; ring
  let q := (m:ℝ)/(N-1)
  have joint i j : (∑ s,p s*(if fold s i=fold s j then 1 else 0))=if i=j then 1 else q := by
    by_cases h : i=j
    · subst j; simp [norm]
    · simp only [h,ite_false]; simpa [K,M,N,q] using balanced i j h
  have quad s : (∑ j,(M*A s j)^2)=∑ i,∑ t,(x i*x t)*(if fold s i=fold s t then 1 else 0) := by
    calc _ = M*(∑ j,(M*A s j)*A s j) := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
         _ = _ := by
           rw [←inner s (A s),mul_sum]; apply sum_congr rfl; intro i _
           rw [show M*(x i*A s (fold s i))=x i*(M*A s (fold s i)) by ring,←sumX,mul_sum]
           exact sum_congr rfl fun t _ => by by_cases h : fold s i=fold s t <;> simp [h,Ne.symm]
  have ex : (∑ s,p s*B s)=(K-1)/(N-1)*V := by
    have eq s : B s=(∑ i,∑ t,(x i*x t)*(if fold s i=fold s t then 1 else 0))/(K*M^2) := by
      rw [←quad]; dsimp only [B]; simp_rw [mul_pow,←mul_sum]; field_simp
    simp_rw [eq,←mul_div_assoc,←sum_div,mul_sum]; rw [sum_comm]
    simp_rw [sum_comm (s:=univ (α:=Ω)) (t:=univ (α:=I))]
    have pt i t : (∑ s,p s*(x i*x t*(if fold s i=fold s t then 1 else 0)))=
        q*(x i*x t)+(if t=i then (1-q)*x i^2 else 0) := by
      simp_rw [show ∀ s,p s*(x i*x t*(if fold s i=fold s t then 1 else 0))=
          (x i*x t)*(p s*(if fold s i=fold s t then 1 else 0)) by intro; ring,←mul_sum,joint]
      by_cases h : t=i <;> simp [h,Ne.symm] <;> ring
    simp_rw [pt,sum_add_distrib,←mul_sum,center,mul_zero]; simp [←mul_sum]; dsimp only [q,V]
    field_simp [n1.ne',show N≠0 from np.ne',mp.ne',KK.ne']; dsimp only [N,K,M]; ring
  refine ⟨single,?_⟩; simp_rw [single,mul_add,sum_add_distrib,←sum_mul,norm,one_mul,
    show ∀ s,p s*((2*K-1)/(K-1)^2*B s)=(2*K-1)/(K-1)^2*(p s*B s) by intro; ring,←mul_sum,ex]
  field_simp

end InformationTheory
