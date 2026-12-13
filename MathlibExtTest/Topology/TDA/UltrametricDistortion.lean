/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.UltrametricDistortion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Comparing open sets and testing extremal ultrametric fits -/

open Set Filter Topology MathlibExt.Topology.TDA

namespace UltrametricDistortionTest

private abbrev openFor {X : Type*} (d : MetricSpace X) (s : Set X) :=
  @IsOpen X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s

private lemma transfer {X : Type*} (d u : MetricSpace X) {b : ℝ} (hb : 0 < b)
    (h : ∀ x y, u.dist x y ≤ b * d.dist x y) {s : Set X} (hs : openFor u s) : openFor d s := by
  apply (@Metric.isOpen_iff X d.toPseudoMetricSpace s).mpr
  intro x hx
  obtain ⟨r, hr, H⟩ := (@Metric.isOpen_iff X u.toPseudoMetricSpace s).mp hs x hx
  refine ⟨r/b, div_pos hr hb, fun y hy ↦ H ?_⟩
  change u.dist y x < r
  change d.dist y x < r / b at hy
  exact (h y x).trans_lt (by simpa only [mul_comm b] using (lt_div_iff₀ hb).mp hy)

-- Jiří Lebl, Basic Analysis I, v6.3, §7.2, Exercise 7.2.9, p. 272, https://www.jirka.org/ra/.
-- Separate constants in the two hypotheses, with the same underlying set.
example {X : Type*} (d u : MetricSpace X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x y, a * d.dist x y ≤ u.dist x y ∧ u.dist x y ≤ b * d.dist x y) (s : Set X) :
    openFor d s ↔ openFor u s := by
  refine ⟨transfer u d (inv_pos.mpr ha) (fun x y ↦ ?_), transfer d u hb (fun x y ↦ (h x y).2)⟩
  rw [← div_eq_inv_mul, le_div_iff₀ ha]; simpa only [mul_comm a] using (h x y).1

-- Five points always admit factor two; five equally spaced points rule out a smaller one.
example {X : Type*} [MetricSpace X] [Fintype X] (hc : Fintype.card X = 5) :
    HasUltrametricFit (dist : X → X → ℝ) 2 ∧
    ¬ HasUltrametricFit (fun i j : Fin 5 ↦ |(i.val : ℝ) - j.val|) (3/2) := by
  have h₄ : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  constructor
  · have H := hasUltrametricFit_sqrt_card_sub_one (X := X) (n := 4) (by decide) hc
    simpa [h₄] using H
  · rw [hasUltrametricFit_integer_segment_iff (n := 4) (by decide)]; norm_num [h₄]

-- On an already ultrametric space the optimal factor is one. This also tests the adjoined
-- one in the ratio set for spaces having no pair of distinct points.
example {X : Type*} [d : MetricSpace X] [hu : IsUltrametricDist X] :
    IsLeast {K | HasUltrametricFit (dist : X → X → ℝ) K} 1 := by
  have he (x y : X) : slDist dist x y = dist x y := le_antisymm (slDist_le dist_nonneg)
    (le_slDist (d := dist) (u := dist) (fun _ _ ↦ le_rfl) dist_self dist_comm
      (fun a b c ↦ hu.dist_triangle_max a b c) x y)
  have hsep (x y : X) (hxy : x ≠ y) : 0 < slDist dist x y := by rw [he]; exact dist_pos.mpr hxy
  have H := isLeast_ultrametric_fit_factor hsep
  simp only [he] at H
  let R := insert (1 : ℝ) {r | ∃ x y : X, x ≠ y ∧ r = dist x y / dist x y}
  have hmax : IsGreatest R 1 := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro r (rfl | ⟨x,y,hxy,rfl⟩)
    · exact le_rfl
    · simp [(dist_pos.mpr hxy).ne']
  have H' := H (show BddAbove R from ⟨1,hmax.2⟩)
  change IsLeast _ (Real.sqrt (sSup R)) at H'
  simpa [hmax.csSup_eq] using H'

private lemma subdivision (a : ℝ) (n : ℕ) : SLEquiv dist |a| (0 : ℝ) (n*a) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul]; exact Relation.EqvGen.refl _
  | succ n ih =>
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
    rw [Real.dist_eq, Nat.cast_add_one]
    have e : (n : ℝ)*a - (n+1)*a = -a := by ring
    rw [e, abs_neg]

-- On the real line, arbitrarily fine subdivisions give zero chain distance between 0 and 1.
-- No finite symmetric factor can fit a genuine ultrametric, despite positive original distance.
example : slDist dist (0 : ℝ) 1 = 0 ∧ ∀ K : ℝ, ¬ HasUltrametricFit (dist : ℝ → ℝ → ℝ) K := by
  have hz : slDist dist (0 : ℝ) 1 = 0 := by
    apply le_antisymm _ (slDist_nonneg ..)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hs := subdivision (1 / ((n : ℝ)+1)) (n+1)
    have H := slDist_le_of_slEquiv (abs_nonneg _) hs
    rw [abs_of_pos (one_div_pos.mpr hp)] at H
    simpa [Nat.cast_add_one, hp.ne'] using H
  refine ⟨hz, fun K h ↦ ?_⟩
  have H := ((hasUltrametricFit_iff_slDist K).mp h).2 (0 : ℝ) 1
  rw [hz, mul_zero, Real.dist_eq] at H; norm_num at H

private lemma nat_unit_chain (n : ℕ) : SLEquiv dist 1 (0 : ℕ) n := by
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    apply Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
    simp [Nat.dist_eq]

-- The half-line of integer points fails for a different reason: no two points collapse,
-- but the ratios for the pairs (0,n) are unbounded.
example : (∀ x y : ℕ, x ≠ y → 0 < slDist dist x y) ∧
    ∀ K : ℝ, ¬ HasUltrametricFit (dist : ℕ → ℕ → ℝ) K := by
  let u (a b : ℕ) : ℝ := if a = b then 0 else 1
  have minor (x y : ℕ) : u x y ≤ slDist dist x y := by
    apply le_slDist (u := u)
    · intro a b; by_cases h : a = b
      · subst b; simp [u]
      · simpa [u, h] using Nat.pairwise_one_le_dist h
    · simp [u]
    · intro a b; simp [u, eq_comm]
    · intro a b c; by_cases hab : a = b
      · subst b; exact le_max_right ..
      · apply le_trans _ (le_max_left ..); simp [u, hab]; split_ifs <;> norm_num
  constructor
  · intro x y hxy; have h := minor x y; simp [u, hxy] at h; linarith
  · intro K h; obtain ⟨n,hn⟩ := exists_nat_gt (K^2)
    have H := ((hasUltrametricFit_iff_slDist K).mp h).2 (0 : ℕ) n
    have hs := slDist_le_of_slEquiv zero_le_one (nat_unit_chain n)
    have hh := H.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg K))
    simp [Nat.dist_eq] at hh; linarith

end UltrametricDistortionTest
