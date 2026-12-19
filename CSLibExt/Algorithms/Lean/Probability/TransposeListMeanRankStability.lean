/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Log-rate stability from mean ranks of an adjacent-promotion list -/

@[expose] public section
namespace RankTilt
open Finset Real

/-- **A list law weights each order exponentially by its log rates times its priority ranks.**
A larger rank means further towards the front. The constant is the log normalizer.
This uses the stationary weights of transpose search; no list transition is needed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives random computations. The
list-weight convention is local. Defined here. -/
noncomputable def mass {n : Nat} (u : Fin n → ℝ) (c : ℝ) (p : Equiv.Perm (Fin n)) :=
  exp ((∑ i : Fin n,u i*(p i).val)-c)

/-- **Mean-rank discrepancies control the squared change of each relative log rate.**
Two normalized search-list laws have all their permutation masses at least $m>0$.
For any two names exchange their slots in a reference order. Their log-rate
contrast change, squared and multiplied by the squared slot separation and $m$,
is at most four times the scalar product of log-rate and mean-rank changes.
Thus even with one mean rank unreported, agreement on the remaining means forces
one common additive change of all log rates, or one scale factor for the rates.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
choices. The quantitative mean-rank inverse is local. Proved here. -/
theorem stability {n : Nat} (u v : Fin n → ℝ) (c d m : ℝ) (mp : 0 < m)
    (s : ∑ p, mass u c p = 1) (t : ∑ p, mass v d p = 1)
    (lower : ∀ p, m ≤ mass u c p ∧ m ≤ mass v d p) :
    let r := fun (f : Equiv.Perm (Fin n) → ℝ) (i : Fin n) => ∑ p : Equiv.Perm (Fin n),f p*(p i).val
    let x := fun i => u i-v i
    let D := ∑ i,x i*(r (mass u c) i-r (mass v d) i)
    (∀ p : Equiv.Perm (Fin n),∀ i j,m*((x i-x j)*((p i).val-(p j).val : ℝ))^2≤4*D) ∧
      (∀ miss,(∀ i,i≠miss → r (mass u c) i=r (mass v d) i) → ∃ k,∀ i,u i=v i+k) := by
  classical
  intro r x D
  let f := mass u c; let g := mass v d
  let L := fun p => log (f p)-log (g p)
  have linear p : L p=∑ i,x i*(p i).val-(c-d) := by
    simp [L,f,g,mass,x,sub_mul,sum_sub_distrib]; ring
  have calcD : D=∑ p,(f p-g p)*L p := by
    have z : (∑ p,(f p-g p)*(c-d))=0 := by
      rw [←sum_mul,sum_sub_distrib,s,t,sub_self,zero_mul]
    have expand p : (f p-g p)*L p=(f p-g p)*(∑ i,x i*(p i).val)-(f p-g p)*(c-d) := by
      rw [linear,mul_sub]
    simp only [expand,sum_sub_distrib,z,sub_zero]
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
    change x i*((∑ p,f p*(p i).val)-(∑ p,g p*(p i).val))=_
    rw [←sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro p _; ring
  have maj {a b : ℝ} (pa : 0<a) (pb : 0<b) (ab : a≤b) (ma : m≤a) :
      m*(log b-log a)^2≤(b-a)*(log b-log a) := by
    have p := log_le_sub_one_of_pos (div_pos pb pa); rw [log_div pb.ne' pa.ne'] at p
    have h : (log b-log a)*a≤b-a := by
      have q := mul_le_mul_of_nonneg_right p pa.le; calc
        _ ≤ _ := q
        _ = _ := by rw [sub_mul,div_mul_cancel₀ _ pa.ne',one_mul]
    have non := sub_nonneg.mpr (log_le_log pa ab)
    nlinarith [mul_le_mul_of_nonneg_right h non,
      mul_nonneg (sub_nonneg.mpr ma) (sq_nonneg (log b-log a))]
  have term p : m*(L p)^2≤(f p-g p)*L p := by
    dsimp only [L]; rcases le_total (g p) (f p) with le|le
    · exact maj (exp_pos _) (exp_pos _) le (lower p).2
    · have h := maj (a:=f p) (b:=g p) (exp_pos _) (exp_pos _) le (lower p).1
      convert h using 1 <;> ring
  have single p : m*(L p)^2≤D := by
    rw [calcD]
    exact (term p).trans (single_le_sum (fun j _ => (mul_nonneg mp.le (sq_nonneg _)).trans
      (term j)) (mem_univ p))
  have bound (p : Equiv.Perm (Fin n)) i j : m*((x i-x j)*((p i).val-(p j).val : ℝ))^2≤4*D := by
    by_cases eq : i=j
    · subst j; simp; nlinarith [single p,mul_nonneg mp.le (sq_nonneg (L p))]
    let q := (Equiv.swap i j).trans p
    let diff := fun k => x k*((p k).val-(q k).val : ℝ)
    have dat : L p-L q=(x i-x j)*((p i).val-(p j).val : ℝ) := by
      rw [linear,linear]
      have same k : diff k=(if k=i then diff i else 0)+(if k=j then diff j else 0) := by
        by_cases ki : k=i <;> by_cases kj : k=j <;> simp_all [diff,q,Equiv.swap_apply_def]
      have sum : (∑ k,diff k)=diff i+diff j := calc
        _ = _ := sum_congr rfl (fun k _ => same k)
        _ = _ := by rw [sum_add_distrib]; simp
      simp only [diff,mul_sub,sum_sub_distrib] at sum
      simp only [q,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at sum
      dsimp only [q,Equiv.trans_apply]; linear_combination sum
    rw [←dat]; nlinarith [single p,single q,mul_nonneg mp.le (sq_nonneg (L p+L q))]
  refine ⟨bound,?_⟩; intro miss obs
  have total (F : Equiv.Perm (Fin n) → ℝ) (h : ∑ p,F p=1) : (∑ i,r F i)=∑ i : Fin n,(i.val:ℝ) := by
    dsimp only [r]; rw [sum_comm]; simp_rw [←mul_sum]
    have inv (p : Equiv.Perm (Fin n)) : (∑ i : Fin n,((p i).val:ℝ))=∑ i : Fin n,(i.val:ℝ) :=
      Equiv.sum_comp p (fun i : Fin n => (i.val:ℝ))
    simp only [inv,←sum_mul,h,one_mul]
  have sums := (total f s).trans (total g t).symm
  have all i : r f i=r g i := by
    by_cases e : i=miss
    · subst i
      rw [←sum_erase_add _ (r f) (mem_univ miss),←sum_erase_add _ (r g) (mem_univ miss)] at sums
      have rest : (∑ i ∈ univ.erase miss,r f i)=∑ i ∈ univ.erase miss,r g i :=
        sum_congr rfl (fun k h => obs k (mem_erase.mp h).1)
      linarith
    · exact obs _ e
  have zero : D=0 := by change (∑ i,x i*(r f i-r g i))=0; simp [all]
  refine ⟨x miss,?_⟩; intro i; by_cases im : i=miss; · subst i; dsimp [x]; ring
  have h := bound (Equiv.refl _) i miss; rw [zero] at h
  have sep : (i.val:ℝ)-(miss.val:ℝ)≠0 := sub_ne_zero.mpr
    (by exact_mod_cast (fun e => im (Fin.ext e)))
  have z : (x i-x miss)*((i.val:ℝ)-miss.val)=0 := by
    change m*((x i-x miss)*((i.val:ℝ)-miss.val))^2≤4*0 at h
    by_contra nz; nlinarith [mul_pos mp (sq_pos_of_ne_zero nz)]
  have e := (mul_eq_zero.mp z).resolve_right sep; dsimp [x] at e ⊢; linarith

end RankTilt
