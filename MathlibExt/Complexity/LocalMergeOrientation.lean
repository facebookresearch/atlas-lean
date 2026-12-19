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

/-- **Costs of merging adjacent pairs and triples determine local score orientation.**
Each site of an ordered histogram has known positive mass and an unknown mean score.
Multiplying the increase in within-bin squared loss by the mass being merged gives the
sum of pairwise squared distances weighted by the products of their two masses. Read
this cost for every neighboring pair and triple. A competing profile has the same costs
exactly when it has the same squared jumps and neighboring jump products. If no jump
vanishes this leaves only translation and global reflection. Across a flat step the
orientation can change without affecting either set of readings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214, expresses product-space influence using
conditional variance. The orientation ambiguity of an ordered score profile from the variance
costs of local merges is proved here. -/
theorem local_merge_orientation (n : ℕ) (w x y : ℕ → ℝ) (pos : ∀ i ≤ n + 1, 0 < w i) :
    let D := fun (f : ℕ → ℝ) i => f (i+1)-f i
    let P := fun f i => w i*w (i+1)*(D f i)^2
    let T := fun f i => P f i+P f (i+1)+w i*w (i+2)*(f (i+2)-f i)^2
    let obs := (∀ i≤n,P x i=P y i) ∧ ∀ i<n,T x i=T y i
    let μ := fun (f : ℕ → ℝ) i => (w i*f i+w (i+1)*f (i+1)+w (i+2)*f (i+2))/
      (w i+w (i+1)+w (i+2))
    (obs ↔ (∀ i≤n,(D x i)^2=(D y i)^2) ∧ ∀ i<n,D x i*D x (i+1)=D y i*D y (i+1)) ∧
      ((∀ i≤n,D x i≠0) → (obs ↔ ∃ c s : ℝ,(s=1 ∨ s= -1) ∧ ∀ i≤n+1,y i=c+s*x i)) ∧
      ∀ f i,i<n → T f i=(w i+w (i+1)+w (i+2))*(w i*(f i-μ f i)^2+
        w (i+1)*(f (i+1)-μ f i)^2+w (i+2)*(f (i+2)-μ f i)^2) := by
  intro D P T obs μ
  have far f i : f (i+2)-f i=D f i+D f (i+1) := by dsimp only [D]; ring
  have first : obs ↔ (∀ i≤n,(D x i)^2=(D y i)^2) ∧
      ∀ i<n,D x i*D x (i+1)=D y i*D y (i+1) := by
    constructor
    · rintro ⟨pairs,triples⟩
      have sq i (hi : i≤n) :=
        mul_left_cancel₀ (mul_pos (pos i (by omega)) (pos (i+1) (by omega))).ne' (pairs i hi)
      refine ⟨sq,fun i hi => ?_⟩
      have z := triples i hi; dsimp only [T] at z
      rw [pairs i hi.le,pairs (i+1) (by omega),far x,far y] at z
      have v : (D x i+D x (i+1))^2=(D y i+D y (i+1))^2 := by
        apply mul_left_cancel₀ (mul_pos (pos i (by omega)) (pos (i+2) (by omega))).ne'
        exact add_left_cancel z
      linarith only [v,sq i hi.le,sq (i+1) (by omega)]
    · rintro ⟨sq,prod⟩; have pair i (hi : i≤n) : P x i=P y i := by dsimp only [P]; rw [sq i hi]
      refine ⟨pair,fun i hi => ?_⟩; dsimp only [T]
      rw [pair i hi.le,pair (i+1) (by omega),far x,far y]
      have z : (D x i+D x (i+1))^2=(D y i+D y (i+1))^2 := by
        linear_combination sq i hi.le+sq (i+1) (by omega)+2*prod i hi
      rw [z]
  refine ⟨first,(fun ne => ⟨?_,?_⟩),?_⟩
  · intro h; obtain ⟨sq,prod⟩ := first.mp h
    let s := D y 0/D x 0; have init : D y 0=s*D x 0 := (div_mul_cancel₀ _ (ne 0 (by omega))).symm
    have one : s^2=1 := by
      dsimp only [s]; rw [div_pow,←sq 0 (by omega),div_self (pow_ne_zero _ (ne 0 (by omega)))]
    have step i (hi : i≤n) : D y i=s*D x i := by
      induction i with
      | zero => exact init
      | succ i ih =>
        have v := prod i (by omega); rw [ih (by omega)] at v
        apply mul_left_cancel₀ (ne i (by omega)); linear_combination -s*v-(D x i*D y (i+1))*one
    refine ⟨y 0-s*x 0,s,?_,?_⟩
    · have z := sq_eq_sq_iff_eq_or_eq_neg.mp (show s^2=(1:ℝ)^2 by linarith only [one]); exact z
    · intro i hi; induction i with
      | zero => ring
      | succ i ih =>
        have z := step i (by omega); dsimp only [D] at z; linarith only [ih (by omega),z]
  · rintro ⟨c,s,one,h⟩; apply first.mpr
    have eq i (hi : i≤n) : D y i=s*D x i := by
      dsimp only [D]; rw [h _ (by omega),h _ (by omega)]; ring
    rcases one with rfl|rfl <;> constructor <;> intro i hi
    · rw [eq _ hi]; ring
    · rw [eq i hi.le,eq (i+1) (by omega)]; ring
    · rw [eq _ hi]; ring
    · rw [eq i hi.le,eq (i+1) (by omega)]; ring
  · intro f i hi; have p := pos i (by omega); have q := pos (i+1) (by omega)
    have r := pos (i+2) (by omega); have non : w i+w (i+1)+w (i+2)≠0 := by positivity
    dsimp only [T,P,D,μ]; field_simp [non]; ring

end MathlibExt.Probability
