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

open Classical in
/-- **Swapping two sites of a stationary Markov triple forces iid blocks.**
Let a finite transition matrix have positive stationary masses. Its three-site law
is unchanged on exchanging the first two sites exactly when each row is the stationary
law conditioned on its class of identical rows. Thus all positive transitions stay in
one class and all sites of that class have positive transition probability. Two-site
reversibility alone is not enough for this conclusion.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.12(c), p. 236, asks about symmetry of two consecutive samples
of the uniform-alphabet noise kernel. The block classification forced by one swap in a
positively stationary Markov triple is proved here. -/
theorem triple_swap_markov_blocks {I : Type*} [Fintype I] (w : I → ℝ)
    (P : I → I → ℝ) (pw : ∀ i, 0 < w i) (row : ∀ i, ∑ j, P i j = 1)
    (station : ∀ j, (∑ i, w i * P i j) = w j) :
    let m := fun i => ∑ k,if P k=P i then w k else 0
    (∀ i j k,w i*P i j*P j k=w j*P j i*P i k) ↔
      ∀ i j,P i j=if P i=P j then w j/m i else 0 := by
  classical
  intro m
  have spec i : 0<m i := (pw i).trans_le (by
    change w i≤∑ k,if P k=P i then w k else 0
    apply (show w i=(if P i=P i then w i else 0) by simp).trans_le
    exact single_le_sum (f := fun k => if P k=P i then w k else 0)
      (fun k _ => by split_ifs <;> first | exact (pw k).le | exact le_rfl) (mem_univ i))
  constructor
  · intro h
    have bal i j : w i*P i j=w j*P j i := by
      have e := sum_congr (s₁ := univ) rfl (fun k _ => h i j k)
      simpa only [←mul_sum,row,mul_one] using e
    have off i j (ne : P i≠P j) : P i j=0 := by
      by_contra nz; apply ne; funext k; have e := h i j k; rw [←bal i j] at e
      exact (mul_left_cancel₀ (mul_ne_zero (pw i).ne' nz) e).symm
    intro i j; split_ifs with eq
    · apply (eq_div_iff (spec i).ne').mpr
      rw [←station j]; dsimp only [m]; rw [mul_sum]; apply sum_congr rfl; intro k _
      by_cases same : P k=P i
      · rw [ite_eq_left same,same]; ring
      · rw [ite_eq_right same,off k j (fun e => same (e.trans eq.symm))]; ring
    · exact off i j eq
  · intro h i j k; by_cases same : P i=P j
    · have ms : m i=m j := by dsimp only [m]; rw [same]
      have a := h i j; have b := h j i; rw [ite_eq_left same] at a; rw [ite_eq_left same.symm] at b
      rw [a,b,same,ms]; ring
    · have a := h i j; have b := h j i
      rw [ite_eq_right same] at a; rw [ite_eq_right (Ne.symm same)] at b; simp [a,b]

end MathlibExt.Probability
