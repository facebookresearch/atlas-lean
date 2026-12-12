/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Pairing consecutive treatments cancels the lowest possible drift noise.**
Assign signs to $4k$ consecutive observations, with equal treatment totals. Let $P_i$ be
the signed prefix at step $i$, starting and ending at zero. Independent random-walk drift
increments with positive variance weights charge $P_i^2$ at each step. An unknown constant
slope adds a positive multiple of $(\sum_i P_i)^2$ to the risk. Its least combined charge
is the sum of the odd-step variance weights. This is attained precisely when every even
prefix returns to zero and the odd prefixes sum to zero. Thus neighboring pairs must contain
opposite signs and half of those pairs must have each orientation. With at least one pair,
alternating signs throughout leaves a nonzero slope error.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660, poses estimation in a noisy linear dynamical
system. Proved here: the exact schedule criterion under both incremental and linear drift.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem drift_balanced_consecutive_pair_design (k : ℕ) (w v : ℕ → ℝ) (b : ℝ)
    (wp : ∀ i, 0 < w i) (vp : ∀ i, 0 < v i) (bp : 0 < b) :
    let n := 2*k; let J := range n
    let good := fun P : ℕ → ℤ => P 0=0 ∧ P (2*n)=0 ∧ ∀ i<2*n,P (i+1)-P i=1 ∨ P (i+1)-P i= -1
    let base := ∑ j∈J,w j
    let R := fun P : ℕ → ℤ => (∑ j∈J,(w j*(P (2*j+1):ℝ)^2+v j*(P (2*j+2):ℝ)^2))+
      b*(∑ j∈J,((P (2*j+1):ℝ)+(P (2*j+2):ℝ)))^2
    (∀ P,good P → base≤R P ∧ (R P=base ↔ (∀ j∈J,P (2*j+2)=0) ∧ (∑ j∈J,P (2*j+1))=0)) ∧
      ∃ P,good P ∧ R P=base := by
  intro n J good base R
  have law (P : ℕ → ℤ) (ok : good P) : base≤R P ∧
      (R P=base ↔ (∀ j∈J,P (2*j+2)=0) ∧ (∑ j∈J,P (2*j+1))=0) := by
    obtain ⟨z,last,move⟩ := ok
    have mod i (hi : i≤2*n) : P i%2=(i:ℤ)%2 := by
      induction i with
      | zero => rw [z]; norm_num
      | succ i ih =>
        have e := ih (by omega); rcases move i (by omega) with m|m <;> push_cast <;> omega
    have odd j (hj : j∈J) : 1≤(P (2*j+1):ℝ)^2 := by
      have eq := mod (2*j+1) (by have := mem_range.mp hj; omega); push_cast at eq
      have p : P (2*j+1)≠0 := by omega
      rcases lt_or_gt_of_ne p with h|h
      · have h' : (P (2*j+1):ℝ)≤ -1 := by exact_mod_cast (by omega : P (2*j+1)≤ -1)
        nlinarith only [h',sq_nonneg ((P (2*j+1):ℝ)+1)]
      · have h' : (1:ℝ)≤P (2*j+1) := by exact_mod_cast (by omega : 1≤P (2*j+1))
        nlinarith only [h',sq_nonneg ((P (2*j+1):ℝ)-1)]
    let D := fun j => w j*((P (2*j+1):ℝ)^2-1)+v j*(P (2*j+2):ℝ)^2
    let S := ∑ j∈J,((P (2*j+1):ℝ)+(P (2*j+2):ℝ))
    have non j (hj : j∈J) : 0≤D j :=
      add_nonneg (mul_nonneg (wp _).le (sub_nonneg.mpr (odd _ hj)))
        (mul_nonneg (vp _).le (sq_nonneg _))
    have gap : R P-base=(∑ j∈J,D j)+b*S^2 := by
      dsimp only [R,base,D,S]; rw [add_sub_right_comm]; congr 1
      rw [←sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
    have nsum := sum_nonneg non; have ndr := mul_nonneg bp.le (sq_nonneg S)
    refine ⟨sub_nonneg.mp (gap ▸ add_nonneg nsum ndr),⟨?_,?_⟩⟩
    · intro e; rw [e,sub_self] at gap; have zero : (∑ j∈J,D j)=0 := by linarith only [gap,nsum,ndr]
      have slope : S=0 := sq_eq_zero_iff.mp
         ((mul_eq_zero.mp (by linarith only [gap,nsum,ndr] : b*S^2=0)).resolve_left bp.ne')
      have even j (hj : j∈J) : P (2*j+2)=0 := by
        have q := (sum_eq_zero_iff_of_nonneg non).mp zero j hj
        have h := mul_nonneg (wp j).le (sub_nonneg.mpr (odd j hj)); dsimp only [D] at q
        have u : v j*(P (2*j+2):ℝ)^2=0 := by
          nlinarith only [q,h,mul_nonneg (vp j).le (sq_nonneg (P (2*j+2):ℝ))]
        exact_mod_cast (sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left (vp j).ne'))
      refine ⟨even,?_⟩
      have e : S=∑ j∈J,(P (2*j+1):ℝ) := sum_congr rfl
        (fun j hj => by rw [even j hj]; simp)
      rw [e] at slope; exact_mod_cast slope
    · rintro ⟨even,bal⟩; have d j (hj : j∈J) : D j=0 := by
        have mv := move (2*j+1) (by have := mem_range.mp hj; omega)
        rw [show 2*j+1+1=2*j+2 by omega,even j hj] at mv
        have zz : P (2*j+1)=1 ∨ P (2*j+1)= -1 := by omega
        dsimp only [D]; rw [even j hj]; rcases zz with z|z <;> rw [z] <;> norm_num
      have e : S=0 := by
        change (∑ j∈J,((P (2*j+1):ℝ)+(P (2*j+2):ℝ)))=0
        rw [sum_congr rfl (fun j hj => by rw [even j hj,Int.cast_zero,add_zero])]
        exact_mod_cast bal
      rw [sum_eq_zero d,e] at gap; exact sub_eq_zero.mp (by linarith only [gap])
  refine ⟨law,?_⟩; let P := fun i : ℕ => if i%2=0 then (0:ℤ) else if i/2<k then 1 else -1
  have e j : P (2*j)=0 := by simp [P]
  have o j : P (2*j+1)=(if j<k then 1 else -1) := by simp [P,Nat.add_mod,show (2*j+1)/2=j by omega]
  have ok : good P := by
    refine ⟨e 0,e n,?_⟩; intro i _; by_cases l : i%2=0
    · obtain ⟨j,rfl⟩ : ∃ j,i=2*j := ⟨i/2,by omega⟩; rw [e,o]; split_ifs <;> norm_num
    · obtain ⟨j,rfl⟩ : ∃ j,i=2*j+1 := ⟨i/2,by omega⟩
      rw [o,show 2*j+1+1=2*(j+1) by omega,e]; split_ifs <;> norm_num
  refine ⟨P,ok,(law _ ok).2.mpr ⟨fun j _ => by rw [show 2*j+2=2*(j+1) by omega,e],?_⟩⟩
  dsimp only [J,n]; rw [two_mul,sum_range_add]; simp_rw [o]
  have left : (∑ x∈range k,if x<k then (1:ℤ) else -1)=k := by
    rw [sum_congr rfl (fun x hx => ite_eq_left (mem_range.mp hx))]; simp
  have right : (∑ x∈range k,if k+x<k then (1:ℤ) else -1)= -(k:ℤ) := by simp
  rw [left,right]; ring

end InformationTheory
