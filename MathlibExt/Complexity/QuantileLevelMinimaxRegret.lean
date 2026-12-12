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

/-- **An equalizer is the unique minimax-regret report for an uncertain quantile level.**
For a finite score law let $F(x)=E[(x-Y)_+]$. The quantile loss, up to a constant in
$x$, is $F(x)-tx$ at level $t$. The possible levels range from $a$ to $b>a$. Suppose
$u<v$ are their respective quantiles, with both levels strictly inside the corresponding
CDF jumps. The unique minimax-regret report is the intersection of the two endpoint
regret curves. It lies strictly between $u$ and $v$. The bound applies against every
competing real report at every level, not just the endpoint competitors.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks about absolute and squared deviations of a
sign reading. The minimax regret forecast for uncertain asymmetric loss on an arbitrary finite
score law is proved here. -/
theorem quantile_level_minimax_regret {I : Type*} [Fintype I] (w y : I → ℝ)
    (pw : ∀ i, 0 ≤ w i) (a b u v : ℝ) (ab : a < b) (uv : u < v)
    (au : (∑ i, if y i < u then w i else 0) < a) (ua : a < (∑ i, if y i ≤ u then w i else 0))
    (bv : (∑ i, if y i < v then w i else 0) < b) (vb : b < (∑ i, if y i ≤ v then w i else 0)) :
    let F := fun x : ℝ => ∑ i,w i*max (x-y i) 0
    let L := fun t x => F x-t*x
    let e := (L a u-L b v)/(b-a); let K := L a e-L a u
    u<e ∧ e<v ∧ K=L b e-L b v ∧
      (∀ t∈Icc a b,∀ z,L t e-L t z≤K) ∧
      ∀ x,(∀ t∈Icc a b,∀ z,L t x-L t z≤K) ↔ x=e := by
  classical
  intro F L e K
  have bounds h x z (xz : x<z) :
      (h≤x → (z-x)*(∑ i,if y i≤h then w i else 0)≤F z-F x) ∧
      (z≤h → F z-F x≤(z-x)*(∑ i,if y i<h then w i else 0)) := by
    dsimp only [F]; rw [←sum_sub_distrib,mul_sum,mul_sum]; constructor
    · intro hx; apply sum_le_sum; intro i _; by_cases le : y i≤h
      · rw [ite_eq_left le,max_eq_left (by linarith : 0≤z-y i),
          max_eq_left (by linarith : 0≤x-y i)]; ring_nf; rfl
      · rw [ite_eq_right le,mul_zero]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (max_le_max_right 0 (sub_le_sub_right xz.le _)) (pw i))
    · intro hz; apply sum_le_sum; intro i _; by_cases lt : y i<h
      · rw [ite_eq_left lt]; have le : max (z-y i) 0≤max (x-y i) 0+(z-x) := by
          apply max_le <;> linarith only [le_max_left (x-y i) 0,le_max_right (x-y i) 0,xz]
        linarith only [mul_le_mul_of_nonneg_left le (pw i)]
      · rw [ite_eq_right lt,max_eq_right (by linarith : z-y i≤0),
          max_eq_right (by linarith : x-y i≤0)]; ring_nf; rfl
  have inc h t (hi : t<(∑ i,if y i≤h then w i else 0)) x z (hx : h≤x) (xz : x<z) : L t x<L t z := by
    dsimp only [L]
    linarith only [(bounds h x z xz).1 hx,mul_lt_mul_of_pos_left hi (sub_pos.mpr xz)]
  have dec h t (lo : (∑ i,if y i<h then w i else 0)<t) x z (zh : z≤h) (xz : x<z) : L t z<L t x := by
    dsimp only [L]
    linarith only [(bounds h x z xz).2 zh,mul_lt_mul_of_pos_left lo (sub_pos.mpr xz)]
  have opt t h (l : (∑ i,if y i<h then w i else 0)<t) (r : t<(∑ i,if y i≤h then w i else 0))
      x : L t h≤L t x := by rcases lt_trichotomy x h with lt|eq|gt
                            · exact (dec h t l _ _ le_rfl lt).le
                            · rw [eq]
                            · exact (inc h t r _ _ le_rfl gt).le
  have be : (b-a)*e=L a u-L b v := by dsimp only [e]; field_simp [(sub_pos.mpr ab).ne']
  have low : u<e := by apply (lt_div_iff₀ (sub_pos.mpr ab)).mpr; have h := dec v b bv u v le_rfl uv
                       dsimp only [L] at h ⊢; linarith only [h]
  have high : e<v := by apply (div_lt_iff₀ (sub_pos.mpr ab)).mpr; have h := inc u a ua u v le_rfl uv
                        dsimp only [L] at h ⊢; linarith only [h]
  have equal : K=L b e-L b v := by dsimp only [K,L] at *; linarith only [be]
  have bound t (ht : t∈Icc a b) z : L t e-L t z≤K := by
    rcases le_total z e with le|le
    · have h := opt a u au ua z; change _≤L a e-L a u; dsimp only [L] at h ⊢
      linarith only [h,mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr le)]
    · have h := opt b v bv vb z; rw [equal]; dsimp only [L] at h ⊢
      linarith only [h,mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr le)]
  refine ⟨low,high,equal,bound,fun x => ⟨fun worst => ?_,fun eq => eq ▸ bound⟩⟩
  rcases lt_trichotomy x e with lt|eq|gt
  · have h := worst b ⟨ab.le,le_rfl⟩ v; rw [equal] at h; linarith only [h,dec v b bv x e high.le lt]
  · exact eq
  · have h := worst a ⟨le_rfl,ab.le⟩ u; change L a x-L a u≤L a e-L a u at h
    linarith only [h,inc u a ua e x low.le gt]

end MathlibExt.Probability
