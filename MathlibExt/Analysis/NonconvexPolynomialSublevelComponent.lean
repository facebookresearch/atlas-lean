/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1047.lean` (google-deepmind/formal-conjectures, commit
1743add1b050bbae87257794a29f68ad2d7d6df8):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-! # A non-convex component of a polynomial sublevel set -/

@[expose] public section

open Polynomial

namespace MathlibExt.Analysis.ErdosProblem1047Wanted

/-- The sublevel set `{ z: |f(z)| ≤ c }` of a polynomial `f ∈ ℂ[x]`. -/
def sublevelSet (f : ℂ[X]) (c : ℝ) : Set ℂ := {z : ℂ | ‖f.eval z‖ ≤ c}

/-- The connected components of a set `s ⊆ ℂ`, viewed as subsets of `ℂ`. -/
def componentsIn (s : Set ℂ) : Set (Set ℂ) :=
  {t : Set ℂ | ∃ z ∈ s, t = connectedComponentIn s z}

/-- The historical claim that maximal-component sublevel sets are convex. -/
def conjecture : Prop :=
  ∀ (f : ℂ[X]) (m : ℕ) (c : ℝ), f.Monic → (f.rootSet ℂ).ncard = m →
    0 < c → (componentsIn (sublevelSet f c)).ncard = m →
      ∀ t ∈ componentsIn (sublevelSet f c), Convex ℝ t

open Set Complex

noncomputable section

-- Between the two roots, the real-axis maximum occurs at 136 / 5. Vertical
-- sections shrink toward the real axis, so this line separates the two lobes.
private def examplePolynomial : ℂ[X] := X ^ 4 * (X - C 34)

private abbrev level : ℝ := 7 * 27 ^ 4
private abbrev cut : ℝ := 136 / 5
private abbrev locus := sublevelSet examplePolynomial level

private def valueSq (x y : ℝ) : ℝ := (x ^ 2 + y ^ 2) ^ 4 * ((x - 34) ^ 2 + y ^ 2)

private lemma mem_locus_iff (z : ℂ) : z ∈ locus ↔ valueSq z.re z.im ≤ level ^ 2 := by
  change ‖examplePolynomial.eval z‖ ≤ level ↔ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ level), Complex.sq_norm]
  simp only [examplePolynomial, eval_mul, eval_pow, eval_X, eval_sub, eval_C, map_mul, map_pow]
  simp [valueSq, Complex.normSq_apply, sq, Complex.sub_re, Complex.sub_im]

private lemma vertical_mem {z : ℂ} (hz : z ∈ locus) {t : ℝ} (ht : t ∈ uIcc 0 z.im) :
    (⟨z.re, t⟩ : ℂ) ∈ locus := by
  have habs : |t| ≤ |z.im| := by
    rcases mem_uIcc.mp ht with h | h
    · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
    · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
  have hsq : t ^ 2 ≤ z.im ^ 2 := sq_le_sq.mpr habs
  rw [mem_locus_iff] at hz ⊢
  apply le_trans _ hz
  dsimp only [valueSq]
  gcongr

private def axisValue (x : ℝ) := x ^ 8 * (x - 34) ^ 2

private lemma real_mem_locus (x : ℝ) : (x : ℂ) ∈ locus ↔ axisValue x ≤ level ^ 2 := by
  rw [mem_locus_iff]
  simp [valueSq, axisValue, ← pow_mul]

private lemma axis_deriv (x : ℝ) :
    HasDerivAt axisValue (x ^ 7 * (x - 34) * (10 * x - 272)) x := by
  have h := ((hasDerivAt_id' x).pow 8).mul (((hasDerivAt_id' x).sub_const 34).pow 2)
  unfold axisValue
  convert h using 1
  simp
  ring

private lemma axis_mono {a b : ℝ}
    (h : ∀ x ∈ Icc a b, 0 ≤ x ^ 7 * (x - 34) * (10 * x - 272)) :
    MonotoneOn axisValue (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (by unfold axisValue; fun_prop) (fun x _ => (axis_deriv x).hasDerivWithinAt)
    (fun x hx => h x (interior_subset hx))

private lemma axis_anti {a b : ℝ}
    (h : ∀ x ∈ Icc a b, x ^ 7 * (x - 34) * (10 * x - 272) ≤ 0) :
    AntitoneOn axisValue (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (by unfold axisValue; fun_prop) (fun x _ => (axis_deriv x).hasDerivWithinAt)
    (fun x hx => h x (interior_subset hx))

private lemma axis_left {x t : ℝ} (hx : x < cut) (ht : t ∈ uIcc 0 x) :
    axisValue t ≤ axisValue x := by
  rcases mem_uIcc.mp ht with h | h
  · apply axis_mono (a := 0) (b := cut) _ ⟨h.1, h.2.trans hx.le⟩ ⟨h.1.trans h.2, hx.le⟩ h.2
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have hy1 : y ≤ 136 / 5 := hy.2
    exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hy0 _) (by linarith)) (by linarith)
  · apply axis_anti (a := x) (b := 0) _ ⟨le_rfl, h.1.trans h.2⟩ h h.1
    intro y hy
    have hy0 : y ≤ 0 := hy.2
    have hy7 : y ^ 7 ≤ 0 := (by decide : Odd 7).pow_nonpos hy0
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos hy7 (by linarith)) (by linarith)

private lemma axis_right {x t : ℝ} (hx : cut < x) (ht : t ∈ uIcc 34 x) :
    axisValue t ≤ axisValue x := by
  rcases mem_uIcc.mp ht with h | h
  · apply axis_mono (a := 34) (b := x) _ h ⟨h.1.trans h.2, le_rfl⟩ h.2
    intro y hy
    have hy0 : 34 ≤ y := hy.1
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (by linarith)) (by linarith)
  · apply axis_anti (a := cut) (b := 34) _ ⟨hx.le, h.1.trans h.2⟩ ⟨hx.le.trans h.1, h.2⟩ h.1
    intro y hy
    have hy0 : 136 / 5 ≤ y := hy.1
    have hy1 : y ≤ 34 := hy.2
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) _) (by linarith)) (by linarith)

private lemma component_along {S : Set ℂ} (g : ℝ → ℂ) {a b : ℝ} (hg : Continuous g)
    (hS : ∀ t ∈ uIcc a b, g t ∈ S) :
    connectedComponentIn S (g a) = connectedComponentIn S (g b) := by
  have hC := isPreconnected_uIcc.image g (s := uIcc a b) hg.continuousOn
  exact connectedComponentIn_eq <| hC.subset_connectedComponentIn
    (mem_image_of_mem g left_mem_uIcc) (image_subset_iff.mpr hS) (mem_image_of_mem g right_mem_uIcc)

-- The vertical segment reaches the real axis. The horizontal segment then reaches its root.
private lemma component_at_root {z : ℂ} (hz : z ∈ locus) {r : ℝ}
    (h : ∀ t ∈ uIcc r z.re, axisValue t ≤ axisValue z.re) :
    connectedComponentIn locus (r : ℂ) = connectedComponentIn locus z := by
  have hc := component_along (fun t : ℝ => (⟨z.re, t⟩ : ℂ)) (a := 0) (b := z.im)
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
    (fun _ ht => vertical_mem hz ht)
  have haxis : (z.re : ℂ) ∈ locus := vertical_mem hz left_mem_uIcc
  apply Eq.trans _ hc
  exact component_along Complex.ofReal Complex.continuous_ofReal fun t ht =>
    (real_mem_locus t).mpr ((h t ht).trans ((real_mem_locus _).mp haxis))

private lemma avoids_cut {z : ℂ} (hz : z ∈ locus) : z.re ≠ cut := by
  have haxis : (z.re : ℂ) ∈ locus := vertical_mem hz left_mem_uIcc
  intro h
  have hh := (real_mem_locus _).mp haxis
  rw [h] at hh
  norm_num [axisValue, cut, level] at hh

private lemma two_components : (componentsIn locus).ncard = 2 := by
  let A := connectedComponentIn locus 0
  let B := connectedComponentIn locus 34
  have h₀ : (0 : ℂ) ∈ locus := by norm_num [mem_locus_iff, valueSq]
  have h₁ : (34 : ℂ) ∈ locus := by norm_num [mem_locus_iff, valueSq]
  have hAB : A ≠ B := by
    intro he
    have h0A : (0 : ℂ) ∈ A := mem_connectedComponentIn h₀
    have h1A : (34 : ℂ) ∈ A := he ▸ mem_connectedComponentIn h₁
    have hI := isPreconnected_connectedComponentIn.intermediate_value h0A h1A
      Complex.continuous_re.continuousOn (show cut ∈ Icc (0 : ℂ).re (34 : ℂ).re by norm_num [cut])
    obtain ⟨z, hz, heq⟩ := hI
    exact avoids_cut (connectedComponentIn_subset _ _ hz) heq
  have he : componentsIn locus = {A, B} := by
    ext T
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases lt_or_gt_of_ne (avoids_cut hz) with hl | hr
      · left
        exact (component_at_root hz (r := 0) (fun _ ht => axis_left hl ht)).symm
      · right
        exact (component_at_root hz (r := 34) (fun _ ht => axis_right hr ht)).symm
    · rintro (h | h)
      · exact ⟨0, h₀, h⟩
      · exact ⟨34, h₁, h⟩
  rw [he, Set.ncard_pair hAB]

private lemma not_convex_left : ¬ Convex ℝ (connectedComponentIn locus 0) := by
  let P : ℂ := ⟨23, 5⟩
  let Q : ℂ := 27
  have left_mem {z : ℂ} (hz : z ∈ locus) (hl : z.re < cut) : z ∈ connectedComponentIn locus 0 := by
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl,
      component_at_root hz (fun t ht => axis_left hl ht)]
    exact mem_connectedComponentIn hz
  have hP : P ∈ connectedComponentIn locus 0 := left_mem (by norm_num [mem_locus_iff, P, valueSq])
    (by norm_num [P, cut])
  have hQ : Q ∈ connectedComponentIn locus 0 := left_mem (by norm_num [mem_locus_iff, Q, valueSq])
    (by norm_num [Q, cut])
  intro hc
  -- The midpoint 25 + (5/2)i is outside the entire sublevel set.
  have hmid := connectedComponentIn_subset locus 0 (hc.midpoint_mem hP hQ)
  norm_num [mem_locus_iff, midpoint_eq_smul_add, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    valueSq, P, Q] at hmid

/-- **Polynomial sublevel sets can have non-convex components.** There exist a monic complex
polynomial $f$, a natural number $m$ and a real number $c>0$ such that $f$ has exactly $m$ distinct
roots, the closed sublevel set $\{z\in\mathbb{C}:|f(z)|\le c\}$ has exactly $m$ connected
components, and at least one of those components is not convex.

The Erdős Problems record (read 10 December 2026) identifies Problem 1047 as a question of Grunsky
reported by Erdős, Herzog and Piranian. It attributes the negative answer to Pommerenke and
describes a family of examples of the form $z^k(z-a)$.

Source: T. F. Bloom, Erdős Problems, Problem 1047, question and commentary on [Po61]
(Ch. Pommerenke, On metric properties of complex polynomials, *Michigan Math. J.* (1961), 97–115),
<https://www.erdosproblems.com/1047>. -/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  have hm : examplePolynomial.Monic := (monic_X.pow 4).mul (monic_X_sub_C _)
  have hr : examplePolynomial.rootSet ℂ = {0, 34} := by
    ext z
    rw [hm.mem_rootSet]
    simp [examplePolynomial, sub_eq_zero]
  have hn : (examplePolynomial.rootSet ℂ).ncard = 2 := by rw [hr, Set.ncard_pair (by norm_num)]
  have hz : (0 : ℂ) ∈ locus := by norm_num [mem_locus_iff, valueSq]
  exact not_convex_left (h examplePolynomial 2 level hm hn (by norm_num) two_components _
    ⟨0, hz, rfl⟩)

end

end MathlibExt.Analysis.ErdosProblem1047Wanted
