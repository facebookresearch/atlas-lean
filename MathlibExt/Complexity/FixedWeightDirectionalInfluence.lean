/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped symmDiff

-- Hypothetical reading, not proved here: if `A` and `B` are the accepted points of a `±1`-valued
-- function on the two slices of the Boolean cube across one coordinate (so `m = 2^(n-1)`), then
-- `d / m` would be that coordinate's influence and `4p(1-p)` the variance of the function.

/-- **Possible symmetric-difference sizes at a fixed total size.** Let $I$ be a nonempty finite
set with decidable equality and $m$ elements, and let $k$ and $d$ be natural numbers with
$k\le 2m$. There are subsets $A,B\subseteq I$ with $|A|+|B|=k$ and $|A\mathbin{\triangle}B|=d$
if and only if $d\le k$, $d\le 2m-k$ and $k-d$ is even. Moreover, if $d\le k$ and
$d\le 2m-k$, then, writing $p=k/(2m)$, we have $d/m\le 2\min(p,1-p)$ and
$2\min(p,1-p)\le 4p(1-p)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.8, p. 61, bounds a coordinate influence by the variance. This
declaration does not state that exercise; it is an auxiliary counting step toward such a bound.
The exact range, its parity condition and attainability are derived here. -/
theorem exists_card_add_card_card_symmDiff_iff {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (k d : ℕ) (hk : k ≤ 2 * Fintype.card I) :
    let m := Fintype.card I
    ((∃ A B : Finset I, A.card+B.card=k ∧ (A ∆ B).card=d) ↔
      d≤k ∧ d≤2*m-k ∧ Even (k-d)) ∧
      (d≤k → d≤2*m-k → let p := (k:ℝ)/(2*m)
        (d:ℝ)/m≤2*min p (1-p) ∧ 2*min p (1-p)≤4*p*(1-p)) := by
  classical
  intro m; constructor
  · constructor
    · rintro ⟨A,B,s,e⟩; have split : (A ∆ B).card=(A\B).card+(B\A).card := by
        rw [symmDiff_def,card_union_of_disjoint]
        exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
      have h₁ := card_sdiff_add_card_inter A B; have h₂ := card_sdiff_add_card_inter B A
      rw [inter_comm B A] at h₂
      have un := card_union_add_card_inter A B; have cap : (A∪B).card≤m := card_le_univ _
      refine ⟨by omega,by omega,⟨(A∩B).card,by omega⟩⟩
    · rintro ⟨dk,dm,h⟩; obtain ⟨t,ht⟩ := h
      have cap : t+d≤m := by omega
      obtain ⟨C,_,ct⟩ := exists_subset_card_eq (s := (univ : Finset I))
        (by simpa [m] using (show t≤m by omega))
      obtain ⟨D,hd,dd⟩ := exists_subset_card_eq (n := d) (s := Cᶜ)
        (by rw [card_compl,ct]; change d≤m-t; omega)
      have dis : Disjoint C D := disjoint_left.mpr fun i hi hj => (mem_compl.mp (hd hj)) hi
      refine ⟨C∪D,C,?_,?_⟩
      · rw [card_union_of_disjoint dis,ct,dd]; omega
      · have eq : (C∪D) ∆ C=D := by
          ext i; simp only [mem_symmDiff,mem_union]
          have e : i∈C → i∈D → False := fun h₁ h₂ => disjoint_left.mp dis h₁ h₂; tauto
        rw [eq,dd]
  · intro dk dm p; have mp : 0<(m:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
    have lim : (k:ℝ)≤2*m := by exact_mod_cast hk
    have dp : (d:ℝ)≤k := by exact_mod_cast dk
    have dq : (d:ℝ)+k≤2*m := by exact_mod_cast (by omega : d+k≤2*m)
    have pp : 0≤p := by dsimp [p]; positivity
    have one : p≤1 := (div_le_one (by positivity)).mpr lim
    constructor
    · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),le_min_iff]; dsimp [p]
      constructor <;> field_simp <;> linarith
    · by_cases half : p≤1-p
      · rw [min_eq_left half]; nlinarith only [mul_nonneg pp (sub_nonneg.mpr half)]
      · rw [min_eq_right (le_of_not_ge half)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr (le_of_not_ge half))]

end MathlibExt.Complexity
