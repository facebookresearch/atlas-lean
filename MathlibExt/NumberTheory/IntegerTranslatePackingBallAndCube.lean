/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Packability for two shapes in the standard lattice

A nonzero integer vector has a coordinate of absolute value at least one. Hence distinct
lattice centers have Euclidean distance at least one. Cubes use the same separation in
a single coordinate, but a closed cube contains the boundary where neighbors first meet.
-/

namespace MathlibExt.NumberTheory
open Metric MeasureTheory Set

/-- **Integer translates pack open balls up to radius one half and closed cubes below side one.**
In positive dimension the open unit cube still packs, and its volume is one.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 13, §1.3,
Examples 13.5 and 13.6, p. 164,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf>. -/
public theorem integer_translate_packing_ball_and_cube (n : ℕ) [NeZero n] (r : ℝ) (hr : 0 < r) :
    let center (a : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ (a i : ℝ))
    let cl (a : Fin n → ℤ) := {x : Fin n → ℝ | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ a i + r}
    let op (a : Fin n → ℤ) := Set.pi Set.univ (fun i ↦ Set.Ioo (a i : ℝ) (a i + 1))
    (Pairwise (fun a b ↦ Disjoint (ball (center a) r) (ball (center b) r)) ↔ r ≤ 1/2) ∧
      (Pairwise (fun a b ↦ Disjoint (cl a) (cl b)) ↔ r < 1) ∧
      Pairwise (fun a b ↦ Disjoint (op a) (op b)) ∧ volume (op 0) = 1 := by
  classical
  intro center cl op
  let u : Fin n → ℤ := Pi.single 0 1
  have u0 : u ≠ 0 := fun h ↦ by simpa [u] using congrFun h 0
  have origin : center 0 = 0 := by ext; simp [center]
  have unit : center u = EuclideanSpace.single 0 1 := by
    ext i; by_cases h : i=0 <;> simp [center,u,h]
  have sep {a b : Fin n → ℤ} (h : a ≠ b) : 1 ≤ dist (center a) (center b) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have low : (1 : ℤ) ≤ |a i-b i| := by rw [le_abs]; omega
    have hi' : (1 : ℝ) ≤ |(a i : ℝ)-b i| := by exact_mod_cast low
    rw [dist_eq_norm]; exact hi'.trans (PiLp.norm_apply_le (center a-center b) i)
  have separated {a b : Fin n → ℤ} {x : Fin n → ℝ} (h : a ≠ b)
      (ha : ∀ i, (a i : ℝ) ≤ x i ∧ x i < a i + 1)
      (hb : ∀ i, (b i : ℝ) ≤ x i ∧ x i < b i + 1) : False := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rcases lt_or_gt_of_ne hi with hh|hh
    · have : a i+1 ≤ b i := by omega
      exact (not_lt_of_ge ((show (a i : ℝ)+1 ≤ b i by exact_mod_cast this).trans (hb i).1)) (ha i).2
    · have : b i+1 ≤ a i := by omega
      exact (not_lt_of_ge ((show (b i : ℝ)+1 ≤ a i by exact_mod_cast this).trans (ha i).1)) (hb i).2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro h; have H := (disjoint_ball_ball_iff hr hr).mp (h u0)
    rw [origin,unit,dist_zero_right,PiLp.norm_single] at H; norm_num at H; linarith
  · intro h a b hab
    exact (disjoint_ball_ball_iff hr hr).mpr ((by linarith : r+r ≤ 1).trans (sep hab))
  · intro h; by_contra! hh
    have hu (i : Fin n) : 0 ≤ u i ∧ u i ≤ 1 := by
      by_cases hi : i=0 <;> simp [u,hi]
    apply (Set.disjoint_left.mp (h u0)) (a := fun i ↦ (u i : ℝ))
    · intro i; exact ⟨le_rfl,by linarith⟩
    · intro i; simp only [Pi.zero_apply,Int.cast_zero,zero_add]
      exact ⟨by exact_mod_cast (hu i).1,(show (u i : ℝ) ≤ 1 by exact_mod_cast (hu i).2).trans hh⟩
  · intro h a b hab; apply Set.disjoint_left.mpr; intro x hx hy
    exact separated hab (fun i ↦ ⟨(hx i).1,by linarith [(hx i).2]⟩)
      (fun i ↦ ⟨(hy i).1,by linarith [(hy i).2]⟩)
  · intro a b hab; apply Set.disjoint_left.mpr; intro x hx hy
    exact separated hab (fun i ↦ ⟨(hx i trivial).1.le,(hx i trivial).2⟩)
      (fun i ↦ ⟨(hy i trivial).1.le,(hy i trivial).2⟩)
  · simp [op,Real.volume_pi_Ioo]

end MathlibExt.NumberTheory
