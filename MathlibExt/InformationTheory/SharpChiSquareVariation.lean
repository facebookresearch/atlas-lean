/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Probability.MarkovMixing

namespace InformationTheory

open Finset
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

private lemma branch_bound {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu' : u < 1) (htu : t + u ≤ 1) :
    (if t ≤ 1/2 then 4*t^2 else t/(1-t)) ≤ t^2/u + t^2/(1-u) := by
  have h : 0 < 1-u := sub_pos.mpr hu'
  have den : 0 < u*(1-u) := mul_pos hu h
  rw [show t^2/u + t^2/(1-u) = t^2 / (u*(1-u)) by field_simp; ring]
  split_ifs with hs
  · apply (le_div_iff₀ den).mpr
    have : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr this)]
  · have h' : 0 < 1-t := by linarith
    have ha : 0 ≤ 1-t-u := by linarith
    have hb : 0 ≤ t-u := by linarith
    have hd : u*(1-u) ≤ t*(1-t) := by nlinarith [mul_nonneg ha hb]
    rw [div_le_div_iff₀ h' den]; nlinarith [mul_le_mul_of_nonneg_left hd ht.le]

/-- **Sharp Pearson lower bound at fixed variation.** For finite probability vectors with
positive reference masses, let $t$ denote their total variation distance. The minimum possible
Pearson divergence is $4t^2$ up to $t=1/2$, then $t/(1-t)$. At each $0\le t<1$ two binary
probability vectors attain this lower bound.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.5.3, Proposition 7.15, (7.32), p. 132, for the lower boundary and binary
attainment. The reference law here has positive atoms.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sharp_chi_square_variation {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    let B := fun t : ℝ => if t ≤ 1/2 then 4*t^2 else t/(1-t)
    B (tvDist p q) ≤ ∑ x, (p x-q x)^2/q x ∧
      ∀ t ∈ Set.Ico (0:ℝ) 1, ∃ a b : Bool → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, 0 < b x) ∧
        ∑ x, a x = 1 ∧ ∑ x, b x = 1 ∧ tvDist a b = t ∧ ∑ x, (a x-b x)^2/b x = B t := by
  classical
  let d := fun x => p x-q x
  let S := univ.filter fun x => 0 ≤ d x
  let N := univ.filter fun x => ¬0 ≤ d x
  let t := ∑ x ∈ S, d x
  let u := ∑ x ∈ S, q x
  have split (f : A → ℝ) : (∑ x ∈ S, f x) + ∑ x ∈ N, f x = ∑ x, f x :=
    sum_filter_add_sum_filter_not _ _ _
  have hneg : ∑ x ∈ N, d x = -t := by
    have h := split d; change t + _ = _ at h
    have hd : ∑ x, d x = 0 := by simp [d,sum_sub_distrib,hp1,hq1]
    rw [hd] at h; linarith
  have hcomp : ∑ x ∈ N, q x = 1-u := by have h := split q; change u + _ = _ at h; linarith
  have htv : tvDist p q = t := by
    rw [tvDist_eq_sum_abs_sub_div_two, ← split (fun x => |p x-q x|)]
    have h1 : ∑ x ∈ S, |d x| = t := sum_congr rfl fun x hx => abs_of_nonneg (mem_filter.mp hx).2
    have h2 : ∑ x ∈ N, |d x| = -(∑ x ∈ N, d x) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun x hx =>
        abs_of_nonpos (le_of_not_ge (mem_filter.mp hx).2)
    change ((∑ x ∈ S, |d x|) + ∑ x ∈ N, |d x|) / 2 = t; rw [h1,h2,hneg]; ring
  have t0 : 0 ≤ t := sum_nonneg fun x hx => (mem_filter.mp hx).2
  constructor
  · rw [htv]; rcases t0.eq_or_lt with h | h
    · simpa [← h] using (sum_nonneg fun x (_ : x ∈ univ) =>
        div_nonneg (sq_nonneg (p x-q x)) (hq x).le)
    have hs : S.Nonempty := by by_contra! he; simp [t,he] at h
    have hn : N.Nonempty := by by_contra! he; simp [he] at hneg; linarith
    have hu := sum_pos (fun x (_ : x ∈ S) => hq x) hs
    have hn' := sum_pos (fun x (_ : x ∈ N) => hq x) hn
    have ht : t+u ≤ 1 := by
      have he : t+u = ∑ x ∈ S, p x := by dsimp [t,u,d]; rw [sum_sub_distrib]; ring
      rw [he, ← hp1]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hp x
    have hb := branch_bound h hu (by rw [hcomp] at hn'; linarith) ht
    have h1 := sq_sum_div_le_sum_sq_div S d (g := q) (fun x _ => hq x)
    have h2 := sq_sum_div_le_sum_sq_div N d (g := q) (fun x _ => hq x)
    rw [hneg,hcomp,neg_sq] at h2
    exact hb.trans ((add_le_add h1 h2).trans_eq (split _))
  · intro z hz
    let v := min (1/2:ℝ) (1-z)
    have hv : 0 < v := lt_min (by norm_num) (sub_pos.mpr hz.2)
    have hhalf : v ≤ 1/2 := min_le_left _ _
    have hvz : v ≤ 1-z := min_le_right _ _
    refine ⟨(fun b => if b then v+z else 1-(v+z)), (fun b => if b then v else 1-v),
      (fun b => by cases b <;> simp <;> linarith [hz.1]),
      (fun b => by cases b <;> simp <;> linarith), ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · rw [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool]; simp [abs_of_nonneg hz.1]
    · rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ite_false, ite_true]
      by_cases h : z ≤ 1/2
      · have hv' : v = 1/2 := min_eq_left (by linarith)
        rw [ite_eq_left h,hv']; ring
      · have hv' : v = 1-z := min_eq_right (by linarith)
        rw [ite_eq_right h,hv']; have hz0 : z ≠ 0 := by linarith
        have hz1 : 1-z ≠ 0 := (sub_pos.mpr hz.2).ne'
        rw [show 1-(1-z) = z by ring]
        field_simp [hz0,hz1]; ring

end InformationTheory
