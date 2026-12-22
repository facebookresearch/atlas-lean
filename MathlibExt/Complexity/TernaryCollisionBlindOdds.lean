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

/-- **Any two positive odds can be the only blind triple-collision settings for ternary mixtures.**
Mix a known three-label reference with one of two unknown alternatives at odds $t$.
For any two prescribed positive settings there are distinct full-support alternatives
and a full-support reference with three distinct masses for which pair collisions
cannot distinguish the mixtures at any positive odds. Triple collisions distinguish
them at every positive setting except exactly the two prescribed ones.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks about collisions of independent samples.
The construction prescribing two blind mixture odds for ternary triple collisions is proved
here. -/
theorem ternary_collision_blind_odds (l h : ℝ) (pl : 0 < l) (lh : l < h) :
    let law := fun p : Fin 3 → ℝ => (∀ i,0<p i) ∧ (∑ i,p i)=1
    let C := fun (p q : Fin 3 → ℝ) (k : ℕ) (t : ℝ) => ∑ i,((p i+t*q i)/(1+t))^k
    ∃ p q r : Fin 3 → ℝ,law p ∧ law q ∧ law r ∧ Function.Injective p ∧ q≠r ∧
      ∀ t>0,C p q 2 t=C p r 2 t ∧ (C p q 3 t=C p r 3 t ↔ t=l ∨ t=h) := by
  intro law C; have ph := pl.trans lh
  let s := 1+3*(l+h+l*h); let Z := 3*s
  have ps : 0<s := by dsimp only [s]; positivity
  have pz : 0<Z := mul_pos (by norm_num) ps
  let A := (![1,0,-1] : Fin 3 → ℝ); let B := (![1,-2,1] : Fin 3 → ℝ)
  let p := fun i => (s+2*l*h*A i)/Z
  let Q := fun (e : ℝ) i => (s-(l+h)*A i+e*(h-l)*B i)/Z
  have sq i (e : ℝ) (sign : e=1 ∨ e= -1) : 0<Q e i := by
    apply div_pos _ pz; rcases sign with rfl|rfl <;> fin_cases i <;> norm_num [A,B,s] <;>
      nlinarith only [pl,ph,lh,mul_pos pl ph]
  have unitQ e : (∑ i,Q e i)=1 := by
    rw [Fin.sum_univ_three]; dsimp [Q,A,B]; field_simp [pz.ne']; dsimp only [Z]; ring
  refine ⟨p,Q 1,Q (-1),⟨?_,?_⟩,⟨fun i => sq i _ (Or.inl rfl),unitQ _⟩,
    ⟨fun i => sq i _ (Or.inr rfl),unitQ _⟩,?_,?_,?_⟩
  · intro i; apply div_pos _ pz
    fin_cases i <;> norm_num [A,s] <;> nlinarith only [pl,ph,mul_pos pl ph]
  · rw [Fin.sum_univ_three]; dsimp [p,A]; field_simp [pz.ne']; dsimp only [Z]; ring
  · intro i j e; dsimp only [p] at e; have eq := (div_left_inj₀ pz.ne').mp e
    have same : A i=A j := by
      apply mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) pl) ph).ne'
      linarith only [eq]
    have inj : Function.Injective A := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A]
    exact inj same
  · intro same; have e := congrFun same 1
    dsimp [Q,A,B] at e; field_simp [pz.ne'] at e; linarith only [e,lh]
  · intro t pt; have den : 0<1+t := by positivity
    have form (e : ℝ) (k : ℕ) : C p (Q e) k t=
        (∑ i : Fin 3,(s*(1+t)+(2*l*h-(l+h)*t)*A i+e*(h-l)*t*B i)^k)/(Z*(1+t))^k := by
      dsimp only [C,p,Q]; rw [Finset.sum_div]; apply sum_congr rfl; intro i _
      rw [←div_pow]; congr 1; field_simp [pz.ne',den.ne']; ring
    rw [form,form,form,form]; simp only [div_left_inj₀ (pow_ne_zero _ (mul_pos pz den).ne')]
    rw [Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]; dsimp [A,B]
    constructor
    · ring
    · rw [←sub_eq_zero]
      have nz : 48*l*h*(h-l)*t≠0 := (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) pl) ph)
        (sub_pos.mpr lh)) pt).ne'
      convert (show 48*l*h*(h-l)*t*((t-l)*(t-h))=0 ↔ t=l ∨ t=h by
        rw [mul_eq_zero,or_iff_right nz,mul_eq_zero,sub_eq_zero,sub_eq_zero]) using 2; ring

end MathlibExt.Probability
