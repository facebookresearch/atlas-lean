/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
# Critical layouts for a cross-shaped erasure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures word disagreement across coordinates. This two-axis
coordinate erasure model and the extremal layout classification are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CriticalCrossErasureProbeGrid
open Finset

/-- **Number of probes lost when one row and one column fail.**
On a finite grid, an occupied cell has entry one and an empty cell entry zero. The intersection
is subtracted once because a probe there is erased by both failures.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures coordinate disagreement. The coupled row and column
erasure bill on a grid of positions is defined here. -/
def loss {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) (i : I) (j : J) :=
  (∑ v,A i v)+(∑ u,A u j)-A i j

private theorem exactRow {I : Type*} [Fintype I] (x y : I → ℤ) (le : ∀ i, x i ≤ y i)
    (sum : (∑ i, x i) = (∑ i, y i)) i : x i = y i := by
  have h : ∑ j,(y j-x j)=0 := by rw [sum_sub_distrib,sum,sub_self]
  exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (le j))).mp
    h i (mem_univ i))).symm

private theorem heavy {I : Type*} [Fintype I] (k : ℤ) (d : I → ℤ)
    (size : (Fintype.card I : ℤ) = 2 * k + 1)
    (budget : (∑ i, d i) = (k + 1) ^ 2 + k ^ 2) (pk : 0 ≤ k) :
    ∃ i,k<d i := by
  by_contra! h; have e := sum_le_sum (s:=(univ : Finset I)) (fun i _ ↦ h i)
  simp only [sum_const,card_univ,nsmul_eq_mul,size,budget] at e; nlinarith only [e,pk]

private theorem blocks {I J : Type*} [Fintype I] [Fintype J] (k : ℤ) (pk : 0 ≤ k)
    (A : I → J → ℤ) (bit : ∀ i j, A i j = 0 ∨ A i j = 1)
    (ni : (Fintype.card I : ℤ) = 2 * k + 1)
    (nj : (Fintype.card J : ℤ) = 2 * k + 1) (mass : (∑ i, ∑ j, A i j) = (k + 1) ^ 2 + k ^ 2)
    (ok : ∀ i j, loss A i j ≤ 2 * k + 1) :
    ∃ u : I → ℤ,∃ v : J → ℤ,(∑ i,u i)=k+1 ∧ (∑ j,v j)=k+1 ∧
      (∀ i,u i=0 ∨ u i=1) ∧ (∀ j,v j=0 ∨ v j=1) ∧ ∀ i j,A i j=if u i=v j then 1 else 0 := by
  classical
  let R := fun i ↦ ∑ j,A i j; let C := fun j ↦ ∑ i,A i j
  have col : (∑ j,C j)=(k+1)^2+k^2 := by dsimp [C]; rw [sum_comm]; exact mass
  obtain ⟨a,ha⟩ := heavy k R ni mass pk; obtain ⟨b,hb⟩ := heavy k C nj col pk
  change ∀ i j,R i+C j-A i j≤2*k+1 at ok
  let U := fun i ↦ if k<R i then (1:ℤ) else 0; let V := fun j ↦ if k<C j then (1:ℤ) else 0
  have ub i : U i=0 ∨ U i=1 := by dsimp [U]; split <;> simp
  have vb j : V j=0 ∨ V j=1 := by dsimp [V]; split <;> simp
  have rb i : R i≤k+U i := by have z := ok i b; have e := bit i b; dsimp [U]; split <;> omega
  have cb j : C j≤k+V j := by have z := ok a j; have e := bit a j; dsimp [V]; split <;> omega
  have lowU : k+1≤∑ i,U i := by
    have e := sum_le_sum (s:=(univ : Finset I)) (fun i _ ↦ rb i)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,ni] at e
    change (∑ i,R i)=_ at mass; nlinarith only [e,mass]
  have lowV : k+1≤∑ j,V j := by
    have e := sum_le_sum (s:=(univ : Finset J)) (fun j _ ↦ cb j)
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,nj] at e; nlinarith only [e,col]
  have rowLe i (hi : k<R i) j : V j≤A i j := by
    have h := ok i j; have z := bit i j; dsimp only [V]; split <;> omega
  have colLe j (hj : k<C j) i : U i≤A i j := by
    have h := ok i j; have z := bit i j; dsimp only [U]; split <;> omega
  have countV : (∑ j,V j)=k+1 := by
    have h : (∑ j,V j)≤R a := sum_le_sum (fun j _ ↦ rowLe a ha j)
    have e := rb a; have f := ub a; omega
  have countU : (∑ i,U i)=k+1 := by
    have h : (∑ i,U i)≤C b := sum_le_sum (fun i _ ↦ colLe b hb i)
    have e := cb b; have f := vb b; omega
  have rows := exactRow R (fun i ↦ k+U i) rb (by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,ni,countU]
    change (∑ i,R i)=_ at mass; rw [mass]; ring)
  have cols := exactRow C (fun j ↦ k+V j) cb (by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,nj,countV,col]; ring)
  have fullrow i (hi : k<R i) : ∀ j,V j=A i j := exactRow V (A i) (rowLe i hi) (by
    change _=R i; rw [rows,countV]; simp [U,hi])
  have fullcol j (hj : k<C j) : ∀ i,U i=A i j := exactRow U (fun i ↦ A i j) (colLe j hj) (by
    change _=C j; rw [cols,countU]; simp [V,hj])
  refine ⟨U,V,countU,countV,ub,vb,?_⟩; intro i j; by_cases hi : k<R i
  · rw [←fullrow i hi j,show U i=1 by simp [U,hi]]; rcases vb j with e|e <;> simp [e]
  · have ui : U i=0 := by simp [U,hi]
    have le v : A i v≤1-V v := by
      by_cases h : k<C v
      · rw [←fullcol v h i,ui]; simp [V,h]
      · have z := bit i v; simp [V,h]; omega
    have eq := exactRow (A i) (fun v ↦ 1-V v) le (by
      change R i=_; rw [rows,ui,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,nj,countV]; ring) j
    rw [eq,ui]; rcases vb j with h|h <;> simp [h]

/-- **At the critical probe count only complementary complete squares minimize worst loss.**
There are $2k+1$ lines of each type, and $(k+1)^2+k^2$ distinct probes. A worst
cross erases at least $2k+1$. That bound is attained by placing square blocks of
sides $k+1$ and $k$ on opposite diagonals. Moreover every optimum is of this form
up to independent row and column permutations: mark exactly $k+1$ lines on each
axis, and occupy a cell precisely when its marks match.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan counts differing positions to define relative distance. This
critical-density classification for a grid subject to a cross erasure is derived here. -/
theorem critical (k : ℕ) :
    let I := Fin (k+1) ⊕ Fin k; let K : ℤ := k
    let legal := fun A : I → I → ℤ ↦ (∀ i j,A i j=0 ∨ A i j=1) ∧ (∑ i,∑ j,A i j)=(K+1)^2+K^2
    IsLeast {t : ℤ | ∃ A,legal A ∧ ∀ i j,loss A i j≤t} (2*K+1) ∧
      ∀ A,legal A → (∀ i j,loss A i j≤2*K+1) → ∃ u v : I → ℤ,(∑ i,u i)=K+1 ∧ (∑ j,v j)=K+1 ∧
        (∀ i,u i=0 ∨ u i=1) ∧ (∀ j,v j=0 ∨ v j=1) ∧ ∀ i j,A i j=if u i=v j then 1 else 0 := by
  intro I K legal; have size : (Fintype.card I:ℤ)=2*K+1 := by simp [I,K]; ring
  refine ⟨⟨?_,?_⟩,?_⟩
  · let A : I → I → ℤ := fun i j ↦ if i.isLeft=j.isLeft then 1 else 0
    have row i : (∑ j,A i j)=if i.isLeft then K+1 else K := by
      change (∑ j : Fin (k+1) ⊕ Fin k,A i j)=_
      rw [Fintype.sum_sum_type]; cases i <;> simp [A,K]
    have col j : (∑ i,A i j)=if j.isLeft then K+1 else K := by
      change (∑ i : Fin (k+1) ⊕ Fin k,A i j)=_
      rw [Fintype.sum_sum_type]; cases j <;> simp [A,K]
    refine ⟨A,⟨fun i j ↦ by dsimp [A]; split <;> simp,?_⟩,?_⟩
    · simp only [row]; change (∑ i : Fin (k+1) ⊕ Fin k,if i.isLeft then K+1 else K)=_
      rw [Fintype.sum_sum_type]; simp [K]; ring
    · intro i j; dsimp only [loss]; rw [row,col]; cases i <;> cases j <;> simp [A] <;> omega
  · rintro t ⟨A,⟨bit,budget⟩,cap⟩
    obtain ⟨i,hi⟩ := heavy K (fun i ↦ ∑ j,A i j) size budget (by positivity)
    obtain ⟨j,hj⟩ := heavy K (fun j ↦ ∑ i,A i j) size
      (by rw [sum_comm]; exact budget) (by positivity)
    have h := cap i j; dsimp only [loss] at h; rcases bit i j with e|e <;> omega
  · rintro A ⟨bit,budget⟩ ok; exact blocks K (by positivity) A bit size size budget ok

end MathlibExt.Combinatorics.CriticalCrossErasureProbeGrid
