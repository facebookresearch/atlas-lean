/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A variable-bias border curve identifies every nested head and tail count.**
List the compositions of the nonempty suffixes of a binary pattern that are also
prefixes. These tally pairs lie on a coordinatewise chain. At head probability $p$,
the border waiting profile sums $1/(p^i(1-p)^j)$ over the chain. Equality at every
interior bias identifies the entire composition inventory. This identifies tallies,
not necessarily the word: at fair bias one cannot even distinguish different tallies
with the same collection of border lengths.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, specifies independent binary coordinates with
individual biases. Identification of a nested border-composition inventory from its full
biased-coin waiting profile is proved here. -/
theorem biased_border_inventory (A B : Finset (ℕ × ℕ))
    (a : ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x) (b : ∀ x ∈ B, ∀ y ∈ B, x ≤ y ∨ y ≤ x) :
    let T := fun (S : Finset (ℕ × ℕ)) (p : ℝ) => ∑ v∈S,1/(p^v.1*(1-p)^v.2)
    (∀ p∈Set.Ioo (0:ℝ) 1,T A p=T B p) ↔ A=B := by
  classical
  intro T
  let chain := fun S : Finset (ℕ × ℕ) => ∀ x∈S,∀ y∈S,x≤y ∨ y≤x
  have top S (ch : chain S) (ne : S.Nonempty) : ∃ z∈S,∀ x∈S,x≤z := by
    obtain ⟨z,hz,best⟩ := exists_max_image S (fun v => v.1+v.2) ne
    refine ⟨z,hz,fun x hx => ?_⟩; rcases ch x hx z hz with l|r; · exact l
    have e := best x hx; obtain ⟨r1,r2⟩ := r; exact ⟨by omega,by omega⟩
  have positive S (h : S.Nonempty) : 0<T S (1/2) := sum_pos (fun i _ => by positivity) h
  have recover (S V : Finset (ℕ × ℕ)) (s v : ℕ × ℕ) (hs : s∈S) (hv : v∈V)
      (sl : ∀ i∈S,i≤s) (vl : ∀ i∈V,i≤v) (same : ∀ p∈Set.Ioo (0:ℝ) 1,T S p=T V p) : s=v := by
    let H := max s.1 v.1; let J := max s.2 v.2
    let w := fun (i : ℕ × ℕ) (p : ℝ) => p^(H-i.1)*(1-p)^(J-i.2)
    let F := fun C p => ∑ i∈C,w i p
    have bounds i (hi : i∈S ∨ i∈V) : i.1≤H ∧ i.2≤J := by
      rcases hi with l|r
      · exact ⟨(sl i l).1.trans (le_max_left ..),(sl i l).2.trans (le_max_left ..)⟩
      · exact ⟨(vl i r).1.trans (le_max_right ..),(vl i r).2.trans (le_max_right ..)⟩
    have term i (hi : i∈S ∨ i∈V) p (hp : p∈Set.Ioo (0:ℝ) 1) :
        p^H*(1-p)^J*(1/(p^i.1*(1-p)^i.2))=w i p := by
      obtain ⟨h,j⟩ := bounds i hi
      have a : p^(H-i.1)*p^i.1=p^H := by rw [←pow_add,Nat.sub_add_cancel h]
      have b : (1-p)^(J-i.2)*(1-p)^i.2=(1-p)^J := by rw [←pow_add,Nat.sub_add_cancel j]
      rw [one_div,←div_eq_mul_inv]; apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hp.1.ne')
        (pow_ne_zero _ (sub_pos.mpr hp.2).ne'))).mpr
      dsimp only [w]; rw [←a,←b]; ring
    have eq : Set.EqOn (F S) (F V) (Set.Ioo (0:ℝ) 1) := by
      intro p hp; have z := congrArg (fun r : ℝ => p^H*(1-p)^J*r) (same p hp)
      dsimp only [T] at z; simp only [mul_sum] at z
      change (∑ i∈S,w i p)=∑ i∈V,w i p
      calc _=∑ i∈S,p^H*(1-p)^J*(1/(p^i.1*(1-p)^i.2)) :=
             sum_congr rfl (fun i hi => (term i (Or.inl hi) p hp).symm)
           _=∑ i∈V,p^H*(1-p)^J*(1/(p^i.1*(1-p)^i.2)) := z
           _=_ := sum_congr rfl (fun i hi => term i (Or.inr hi) p hp)
    have ct C : Continuous (F C) := by dsimp only [F,w]; fun_prop
    have eq' := eq.closure (ct S) (ct V); rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at eq'
    have extremes (C : Finset (ℕ × ℕ)) (u : ℕ × ℕ) (hu : u∈C) (dom : ∀ i∈C,i≤u)
        (bound : ∀ i∈C,i.1≤H ∧ i.2≤J) : (0<F C 0 ↔ H=u.1) ∧ (0<F C 1 ↔ J=u.2) := by
      have nx i : 0≤w i 0 := by dsimp only [w]; positivity
      have ny i : 0≤w i 1 := by dsimp only [w]; positivity
      constructor
      · constructor
        · intro hit; by_contra ne; have z : F C 0=0 := sum_eq_zero (fun i hi => by
            have gt : i.1<H := (dom i hi).1.trans_lt ((bound u hu).1.lt_of_ne (Ne.symm ne))
            simp [w,Nat.sub_ne_zero_of_lt gt]); linarith only [hit,z]
        · intro e; exact lt_of_lt_of_le (show 0<w u 0 by simp [w,e])
            (single_le_sum (fun i _ => nx i) hu)
      · constructor
        · intro hit; by_contra ne; have z : F C 1=0 := sum_eq_zero (fun i hi => by
            have gt : i.2<J := (dom i hi).2.trans_lt ((bound u hu).2.lt_of_ne (Ne.symm ne))
            simp [w,Nat.sub_ne_zero_of_lt gt]); linarith only [hit,z]
        · intro e; exact lt_of_lt_of_le (show 0<w u 1 by simp [w,e])
            (single_le_sum (fun i _ => ny i) hu)
    have z := extremes S s hs sl (fun i hi => bounds i (Or.inl hi))
    have y := extremes V v hv vl (fun i hi => bounds i (Or.inr hi))
    have e0 := eq' (show (0:ℝ)∈Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    have e1 := eq' (show (1:ℝ)∈Set.Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    rw [e0] at z; rw [e1] at z; apply Prod.ext
    · have same := z.1.symm.trans y.1; dsimp only [H] at same; rcases le_total s.1 v.1 with h|h
      · exact (same.mpr (max_eq_right h)).symm.trans (max_eq_right h)
      · exact (max_eq_left h).symm.trans (same.mp (max_eq_left h))
    · have same := z.2.symm.trans y.2; dsimp only [J] at same; rcases le_total s.2 v.2 with h|h
      · exact (same.mpr (max_eq_right h)).symm.trans (max_eq_right h)
      · exact (max_eq_left h).symm.trans (same.mp (max_eq_left h))
  constructor
  · intro eq; induction A using Finset.strongInductionOn generalizing B
    rename_i S ih
    by_cases hS : S.Nonempty
    · by_cases hB : B.Nonempty
      · obtain ⟨s,hs,sl⟩ := top S a hS; obtain ⟨v,hv,vl⟩ := top B b hB
        obtain rfl := recover S B s v hs hv sl vl eq
        have sub := ih (S.erase s) (erase_ssubset hs) (B := B.erase s)
          (fun i hi j hj => a i (mem_of_mem_erase hi) j (mem_of_mem_erase hj))
          (fun i hi j hj => b i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) (fun p hp => by
            have v := eq p hp; dsimp only [T] at v ⊢
            rw [←sum_erase_add _ _ hs,←sum_erase_add _ _ hv] at v; exact add_right_cancel v)
        rw [←insert_erase hs,←insert_erase hv,sub]
      · rw [not_nonempty_iff_eq_empty.mp hB] at eq; have z := eq (1/2) (by constructor <;> norm_num)
        have emp : T ∅ (1/2)=0 := by simp [T]
        exact False.elim ((positive S hS).ne' (z.trans emp))
    · have e := not_nonempty_iff_eq_empty.mp hS; subst S; by_contra ne
      have hB := nonempty_iff_ne_empty.mpr (Ne.symm ne)
      have z := eq (1/2) (by constructor <;> norm_num)
      have emp : T ∅ (1/2)=0 := by simp [T]
      exact (positive B hB).ne (emp.symm.trans z)
  · rintro rfl; exact fun _ _ => rfl

end MathlibExt.Probability
