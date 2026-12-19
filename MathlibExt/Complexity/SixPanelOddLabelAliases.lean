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
open Finset Set
open scoped BigOperators

/-- **The uniform minority-label report can hide two different two-heavy six-draw sources.**
From six iid draws on seven positive labels keep the odd label when the multiplicities
are five and one. Erase the frequency of acceptance. A uniform report forces either
a uniform source or exactly two probability heights with at most two heavy labels.
For a fixed heavy set its size and the ratio of the heights satisfy the polynomial
below; this condition is sufficient. With two specified heavy labels there are ratios
on *both* sides of $3/2$ producing that very same uniform report.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite independent sampling. The
six-draw minority-report ambiguity is proved here. -/
theorem six_panel_odd_label_aliases :
    let read := fun (p : Fin 7 → ℝ) i => p i*((∑ j,(p j)^5)-(p i)^5)
    let flat := fun p => ∀ i j,read p i=read p j
    let K := fun (m : ℕ) z => ((m:ℝ)-1)*z^5-(z^4+z^3+z^2+z)+(6-m)
    (∀ p : Fin 7 → ℝ,(∀ i,0<p i) → (∑ i,p i)=1 → (flat p ↔
      (∀ i,p i=1/7) ∨ ∃ (S : Finset (Fin 7)) (b z : ℝ),0<b ∧ 1<z ∧ S.Nonempty ∧
        S.card≤2 ∧ K S.card z=0 ∧ ∀ i,p i=if i∈S then b*z else b)) ∧
      ∃ z∈Ioo (1:ℝ) (3/2),∃ Z∈Ioo (3/2:ℝ) 2,K 2 z=0 ∧ K 2 Z=0 := by
  classical
  intro read flat K
  let G := fun x b : ℝ => x^5+x^4*b+x^3*b^2+x^2*b^3+x*b^4+b^5
  have diff (p : Fin 7 → ℝ) i j (ne : p i≠p j) :
      read p i=read p j ↔ (∑ k,(p k)^5)=G (p i) (p j) := by
    have eq : read p i-read p j=(p i-p j)*((∑ k,(p k)^5)-G (p i) (p j)) := by dsimp [read,G]; ring
    rw [←sub_eq_zero,eq]; refine ⟨?_,fun e => by rw [e]; ring⟩
    exact fun e => sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))
  have sums (S : Finset (Fin 7)) (a b : ℝ) :
      (∑ i : Fin 7,(if i∈S then a else b)^5)=(S.card:ℝ)*a^5+(7-S.card)*b^5 := by
    have eq i : (if i∈S then a else b)^5=(if i∈S then a^5-b^5 else 0)+b^5 := by split_ifs <;> ring
    simp_rw [eq]; rw [sum_add_distrib]; simp; ring
  have algebra (m : ℕ) (b z : ℝ) : ((m:ℝ)*(b*z)^5+(7-m)*b^5)-G (b*z) b=b^5*K m z := by
    dsimp [G,K]; ring
  constructor
  · intro p pp unit; constructor
    · intro f; obtain ⟨i,_,lo⟩ := (univ : Finset (Fin 7)).exists_min_image p univ_nonempty
      obtain ⟨j,_,hi⟩ := (univ : Finset (Fin 7)).exists_max_image p univ_nonempty
      by_cases eq : p j=p i
      · left
        have all k : p k=p i := le_antisymm ((hi k (mem_univ k)).trans_eq eq) (lo k (mem_univ k))
        simp_rw [all] at unit; simp at unit; intro k; rw [all]; linarith only [unit]
      · right; let S := univ.filter fun k => p k=p j; let b := p i; let z := p j/b
        have lt := lt_of_le_of_ne (lo j (mem_univ j)) (Ne.symm eq); have pb := pp i
        have zz : 1<z := (one_lt_div pb).mpr lt
        have split k : p k=p j ∨ p k=p i := by
          by_cases low : p k=p i
          · exact Or.inr low
          left; by_contra ne; have small := lt_of_le_of_ne (hi k (mem_univ k)) ne
          have v := (diff p k i low).mp (f k i); have w := (diff p j i eq).mp (f j i)
          have less : G (p k) (p i)<G (p j) (p i) := by dsimp only [G]; have := pp k; gcongr
          exact less.ne (v.symm.trans w)
        have shape k : p k=if k∈S then b*z else b := by
          dsimp only [S,z,b]; simp only [mem_filter,Finset.mem_univ,true_and]; split_ifs with h
          · rw [h]; field_simp
          · exact (split k).resolve_left h
        have k0 : K S.card z=0 := by
          have val := (diff p j i eq).mp (f j i); have pj : p j=b*z := by dsimp [z,b]; field_simp
          change (∑ k,(p k)^5)=G (p j) b at val; rw [pj] at val; simp_rw [shape] at val
          rw [sums] at val
          have e := (algebra S.card b z).symm.trans (sub_eq_zero.mpr val)
          exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ pb.ne')
        have two : S.card≤2 := by
          by_contra! many; have big : 3≤(S.card:ℝ) := by exact_mod_cast many
          let x := z-1; have px : 0<x := sub_pos.mpr zz
          have expand : K S.card z=1+((S.card:ℝ)-3)*(z^5-1)+
              (x^5*2+9*x^4+15*x^3+10*x^2) := by dsimp only [K,x]; ring
          have positive : 0≤((S.card:ℝ)-3)*(z^5-1) := mul_nonneg (sub_nonneg.mpr big)
            (sub_nonneg.mpr (one_le_pow₀ zz.le))
          rw [expand] at k0; have non : 0≤x^5*2+9*x^4+15*x^3+10*x^2 := by positivity
          linarith only [k0,positive,non]
        exact ⟨S,b,z,pb,zz,⟨j,by simp [S]⟩,two,k0,shape⟩
    · rintro (uniform|⟨S,b,z,pb,zz,live,two,k0,shape⟩)
      · intro i j; simp [read,uniform]
      · have val : (∑ i,(p i)^5)=G (b*z) b := by
          simp_rw [shape]; rw [sums]; apply sub_eq_zero.mp; rw [algebra,k0,mul_zero]
        intro i j; dsimp only [read]; rw [val,shape i,shape j]
        split_ifs <;> dsimp only [G] <;> ring
  · have con : Continuous (K 2) := by dsimp [K]; fun_prop
    obtain ⟨z,hz,eq⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)≤3/2) con.continuousOn
      (show 0∈Icc (K 2 (3/2)) (K 2 1) by norm_num [K])
    obtain ⟨Z,hZ,eq'⟩ := intermediate_value_Icc (by norm_num : (3/2:ℝ)≤2) con.continuousOn
      (show 0∈Icc (K 2 (3/2)) (K 2 2) by norm_num [K])
    exact ⟨z,⟨lt_of_le_of_ne hz.1 (by rintro rfl; norm_num [K] at eq),
      lt_of_le_of_ne hz.2 (by rintro rfl; norm_num [K] at eq)⟩,
      Z,⟨lt_of_le_of_ne hZ.1 (by rintro rfl; norm_num [K] at eq'),
        lt_of_le_of_ne hZ.2 (by rintro rfl; norm_num [K] at eq')⟩,eq,eq'⟩

end MathlibExt.Probability
