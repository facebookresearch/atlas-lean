/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

private lemma centroid {X : Type*} [Fintype X] (w v : X → ℝ) (nn : ∀ x, 0 ≤ w x) :
    ∃ a : ℝ, ∀ b : ℝ, (∑ i, w i*(v i-b)^2) =
      (∑ i, w i*(v i-a)^2) + (∑ i, w i)*(a-b)^2 := by
  let s := ∑ i, w i
  let a := (∑ i, w i*v i)/s
  have cancel : ∑ i, w i*(v i-a) = 0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul]; by_cases h : s = 0
    · have hz (i : X) := (sum_eq_zero_iff_of_nonneg (fun x _ => nn x)).mp h i (mem_univ i)
      simp [hz]
    · exact sub_eq_zero.mpr (by change _ = s * (_ / s); field_simp)
  refine ⟨a,fun b => ?_⟩
  have atom i : w i*(v i-b)^2 = w i*(v i-a)^2 + w i*(a-b)^2 + 2*(a-b)*(w i*(v i-a)) := by ring
  simp_rw [atom]; rw [sum_add_distrib, sum_add_distrib, ←sum_mul, ←mul_sum, cancel]; ring

/-- **A midpoint threshold attains the best two-level quantizer for a finite real source.**
Give each source letter a nonnegative weight and a real value. Among all binary encoders
and pairs of reconstruction levels, the minimum weighted squared error is attained by two
ordered levels $a\le b$, mapping values at or below the midpoint of the two levels to the lower
level and values above it to the upper level. Ties,
repeated source values, unused labels and zero masses are allowed. This is global
attainment, not a claim that any initialization of Lloyd's iteration finds the minimum.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
author edition of August 16, 2024, §24.1.3, (24.5), p. 480, and Theorem 24.1(2), p. 481: an
optimal scalar quantizer exists and is a centroidal Voronoi tessellation, so with two levels on
the line its cells are the two sides of the midpoint. The book states Theorem 24.1 without proof
and credits it to S. P. Lloyd, *Least squares quantization in PCM*, IEEE Trans. Inform. Theory
28 (1982) (not read; unverified). -/
public theorem ordered_two_center_quantization {X : Type*} [Fintype X]
    (w v : X → ℝ) (hn : ∀ x, 0 ≤ w x) :
    let risk := fun (f : X → ℝ) => ∑ x, w x*(v x-f x)^2
    ∃ a b : ℝ, a ≤ b ∧
      ∀ (enc : X → Bool) (levels : Bool → ℝ),
        risk (fun x => if 2*v x ≤ a+b then a else b) ≤ risk (levels ∘ enc) := by
  classical
  intro risk
  let weight (f : X → Bool) (c : Bool) (x : X) := if f x = c then w x else 0
  have pos f c x : 0 ≤ weight f c x := by
    dsimp only [weight]; split_ifs <;> first | exact hn _ | rfl
  choose center spec using fun f c => centroid (weight f c) v (pos f c)
  have cells (f : X → Bool) (g : Bool → ℝ) :
      risk (g ∘ f) = ∑ c, ∑ x, weight f c x * (v x-g c)^2 := by
    rw [sum_comm]; apply sum_congr rfl; intro x _; cases e : f x <;> simp [weight,e]
  have best f (g : Bool → ℝ) : risk (center f ∘ f) ≤ risk (g ∘ f) := by
    rw [cells,cells]; apply sum_le_sum; intro c _; rw [spec f c (g c)]
    exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg (fun x _ => pos f c x)) (sq_nonneg _))
  obtain ⟨f,_,hf⟩ := exists_min_image (univ : Finset (X → Bool))
    (fun g => risk (center g ∘ g)) univ_nonempty
  let a := min (center f false) (center f true)
  let b := max (center f false) (center f true)
  have ab : a ≤ b := min_le_max
  have near (x : X) : (v x-(if 2*v x ≤ a+b then a else b))^2 ≤ (v x-center f (f x))^2 := by
    have pair : center f (f x) = a ∨ center f (f x) = b := by
      dsimp only [a,b]; cases f x <;> rcases le_total (center f false) (center f true) with h|h <;>
        simp [h]
    by_cases h : 2*v x ≤ a+b
    · rw [ite_eq_left h]; rcases pair with eq|eq <;> rw [eq]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr h)]
    · rw [ite_eq_right h]; rcases pair with eq|eq <;> rw [eq]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr (le_of_not_ge h))]
  refine ⟨a,b,ab,fun g c => le_trans ?_ ((hf g (mem_univ _)).trans (best g c))⟩
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (near x) (hn x))

end InformationTheory
