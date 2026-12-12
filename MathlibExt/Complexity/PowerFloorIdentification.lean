/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset
open scoped BigOperators

/-- **Three distinct base masses separate a normalized power tilt from uniform contamination.**
On a finite alphabet a positive mass profile $p$ is known. Normalize its positive
power $p^s$ to obtain a signal distribution, then mix that distribution with a uniform
background. If the signal fraction is positive and the base has three different mass
levels, the observed bin probabilities determine both the exponent and the fraction.
No bin has to be pure signal or pure background.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.20, p. 29, describes densities on the uniform cube. The
separation of a normalized power tilt and a uniform background on a finite alphabet is proved
here. -/
theorem power_floor_identification {I : Type*} [Fintype I] (p : I → ℝ) (pp : ∀ i, 0 < p i)
    (i j k : I) (ij : p i < p j) (jk : p j < p k) (s t u v : ℝ)
    (ps : 0 < s) (pt : 0 < t) (pu : 0 < u) (pv : 0 < v) :
    let Z := fun s : ℝ => ∑ i,(p i)^s
    let R := fun s u i => (1-u)/(Fintype.card I:ℝ)+u*(p i)^s/Z s
    ((R s u i=R t v i ∧ R s u j=R t v j ∧ R s u k=R t v k) ↔ s=t ∧ u=v) := by
  classical
  intro Z R
  have nz a : 0<Z a := sum_pos (fun x _ => rpow_pos_of_pos (pp x) _) ⟨i,mem_univ i⟩
  have impossible (s t u v : ℝ) (ps : 0<s) (pv : 0<v) (lt : s<t)
      (ei : R s u i=R t v i) (ej : R s u j=R t v j) (ek : R s u k=R t v k) : False := by
    let r := t/s; have big : 1<r := (one_lt_div ps).mpr lt
    let h := fun l => (p l)^s
    have pos l : 0<h l := rpow_pos_of_pos (pp l) s
    have a : h i<h j := rpow_lt_rpow (pp i).le ij ps
    have b : h j<h k := rpow_lt_rpow (pp j).le jk ps
    have compose l : (p l)^t=(h l)^r := by
      dsimp only [h]; rw [←rpow_mul (pp l).le]; congr 1; dsimp only [r]; field_simp
    have slope := (strictConvexOn_rpow big).slope_strict_mono_adjacent (pos i).le (pos k).le a b
    have gap l m (lth : h l<h m) (x : R s u l=R t v l) (y : R s u m=R t v m) :
        ((h m)^r-(h l)^r)/(h m-h l)=(u/Z s)/(v/Z t) := by
      dsimp only [R] at x y; rw [compose] at x y
      have e : (v/Z t)*((h m)^r-(h l)^r)=(u/Z s)*(h m-h l) := by
        dsimp only [h]; linear_combination x-y
      apply (div_eq_div_iff (sub_pos.mpr lth).ne' (div_pos pv (nz t)).ne').mpr
      linear_combination e
    change ((h j)^r-(h i)^r)/(h j-h i)<((h k)^r-(h j)^r)/(h k-h j) at slope
    rw [gap _ _ a ei ej,gap _ _ b ej ek] at slope; exact (lt_irrefl _ slope)
  constructor
  · rintro ⟨a,b,c⟩; have eq : s=t := by
      rcases lt_trichotomy s t with l|l|l
      · exact False.elim (impossible s t u v ps pv l a b c)
      · exact l
      · exact False.elim (impossible t s v u pt pu l a.symm b.symm c.symm)
    subst t; dsimp only [R] at a b
    have contrast : (p i)^s-(p j)^s≠0 := sub_ne_zero.mpr (rpow_lt_rpow (pp i).le ij ps).ne
    refine ⟨rfl,mul_right_cancel₀ contrast ?_⟩
    field_simp [(nz s).ne'] at a b; linear_combination a-b
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,rfl⟩

end MathlibExt.Probability
