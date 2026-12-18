/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.MonotoneOperator
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-!
# Tests for monotone and maximally monotone operators

* On every real inner product space, the identity operator `x ↦ {x}` is `1`-strongly monotone
  and maximally monotone, and the identity map is `1`-cocoercive. The operator with empty graph
  is monotone but not maximally monotone.
* On `ℝ`: `x ↦ {2 x}` is `2`-strongly monotone but not `3`-strongly monotone; `x ↦ {-x}` is not
  monotone, yet `(-1)`-strongly monotone, as the constant may be any real number; `x ↦ x / 2`
  is `2`-cocoercive but not `3`-cocoercive.
* The Heaviside step on `ℝ`, `{0}` for `x ≤ 0` and `{1}` for `x > 0`, is monotone but not
  maximally monotone, directly and through `isMaximallyMonotone_iff_maximal`: the operator with
  `[0, 1]` at `0` is monotone, contains it and is maximally monotone. This is the example in
  [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, authors' PDF of 20 April 2023 (Example 2.2, p. 28)][ryu2023largescale].
* The map `z ↦ {-i z}` of `ℂ`, a real inner product space of dimension `2`, is maximally
  monotone, but neither `μ`-strongly monotone nor `β`-cocoercive for any positive constant. In
  the coordinates `(re z, im z)` it is the map `(x₁, x₂) ↦ (x₂, -x₁)`, which
  [E. K. Ryu and W. Yin, *Large-Scale Convex Optimization: Algorithms & Analyses via Monotone
  Operators*, authors' PDF of 20 April 2023 (§2.2.1, p. 29)][ryu2023largescale] give as an
  operator that is maximally monotone but not cocoercive.
* With the constant `0`, strong monotonicity is monotonicity and cocoercivity of `B` is
  monotonicity of `x ↦ {B x}`; with a nonnegative constant, both imply monotonicity.
-/

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.MonotoneOperator

namespace MathlibExtTest.Analysis.Convex.MonotoneOperator

/-! ### Any real inner product space -/

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The identity operator is `1`-strongly monotone. -/
example : IsStronglyMonotone 1 (fun x : H => {x}) := by
  intro x u hu y v hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu hv
  rw [one_mul, real_inner_self_eq_norm_sq]

/-- The identity operator is maximally monotone: a pair `(x, u)` that is monotonically related
to the point `(m, m)` of its graph, with `m = (x + u) / 2`, has `u = x`. -/
example : IsMaximallyMonotone (fun x : H => {x}) := by
  refine ⟨fun x u hu y v hv => ?_, fun x u h => ?_⟩
  · rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    exact real_inner_self_nonneg
  · set m : H := x + (1 / 2 : ℝ) • (u - x)
    have hm := @h m m (Set.mem_singleton m)
    have e1 : u - m = (1 / 2 : ℝ) • (u - x) := by simp only [m]; module
    have e2 : x - m = (-(1 / 2) : ℝ) • (u - x) := by simp only [m]; module
    rw [e1, e2, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hm
    have hux : ‖u - x‖ = 0 := by nlinarith [norm_nonneg (u - x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hux)

/-- The identity map is `1`-cocoercive. -/
example : IsCocoercive 1 (id : H → H) := by
  intro x y
  rw [one_mul, id, id, real_inner_self_eq_norm_sq]

/-- The operator with empty graph is monotone. -/
example : IsMonotone (fun _ : H => (∅ : Set H)) := fun _ _ hu => hu.elim

/-- The operator with empty graph is not maximally monotone: every pair is monotonically related
to its graph, but none belongs to it. -/
example : ¬ IsMaximallyMonotone (fun _ : H => (∅ : Set H)) := fun h =>
  h.2 0 0 fun _ _ hv => hv.elim

/-- With the constant `0`, strong monotonicity is monotonicity. -/
example (A : H → Set H) : IsStronglyMonotone 0 A ↔ IsMonotone A := by
  simp only [IsStronglyMonotone, IsMonotone, zero_mul]

/-- With the constant `0`, cocoercivity of `B` is monotonicity of the operator `x ↦ {B x}`. -/
example (B : H → H) : IsCocoercive 0 B ↔ IsMonotone (fun x => {B x}) := by
  constructor
  · intro h x u hu y v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    simpa using h x y
  · intro h x y
    simpa using h (Set.mem_singleton (B x)) (Set.mem_singleton (B y))

/-- A `μ`-strongly monotone operator with `μ ≥ 0` is monotone. -/
example {μ : ℝ} (hμ : 0 ≤ μ) {A : H → Set H} (h : IsStronglyMonotone μ A) : IsMonotone A :=
  fun _ _ hu _ _ hv => (mul_nonneg hμ (sq_nonneg _)).trans (h hu hv)

/-- If `B` is `β`-cocoercive with `β ≥ 0`, the operator `x ↦ {B x}` is monotone. -/
example {β : ℝ} (hβ : 0 ≤ β) {B : H → H} (h : IsCocoercive β B) :
    IsMonotone (fun x => {B x}) := by
  intro x u hu y v hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu hv
  exact (mul_nonneg hβ (sq_nonneg _)).trans (h x y)

end General

/-! ### Operators on `ℝ` -/

/-- `x ↦ {2 x}` is `2`-strongly monotone on `ℝ`. -/
example : IsStronglyMonotone 2 (fun x : ℝ => {2 * x}) := by
  intro x u hu y v hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu hv
  rw [Real.norm_eq_abs, sq_abs, Real.inner_apply]
  nlinarith

/-- `x ↦ {2 x}` is not `3`-strongly monotone on `ℝ`: at `x = 1`, `y = 0`. -/
example : ¬ IsStronglyMonotone 3 (fun x : ℝ => {2 * x}) := by
  intro h
  have h10 := @h 1 (2 * 1) (Set.mem_singleton _) 0 (2 * 0) (Set.mem_singleton _)
  norm_num [Real.inner_apply] at h10

/-- `x ↦ {-x}` is not monotone on `ℝ`: at `x = 1`, `y = 0`. -/
example : ¬ IsMonotone (fun x : ℝ => {-x}) := by
  intro h
  have h10 := @h 1 (-1) (Set.mem_singleton _) 0 (-0) (Set.mem_singleton _)
  norm_num [Real.inner_apply] at h10

/-- `x ↦ {-x}` is `(-1)`-strongly monotone on `ℝ`: the constant may be negative. -/
example : IsStronglyMonotone (-1) (fun x : ℝ => {-x}) := by
  intro x u hu y v hv
  rw [Set.mem_singleton_iff] at hu hv
  subst hu hv
  rw [Real.norm_eq_abs, sq_abs, Real.inner_apply]
  nlinarith

/-- `x ↦ x / 2` is `2`-cocoercive on `ℝ`. -/
example : IsCocoercive 2 (fun x : ℝ => x / 2) := by
  intro x y
  rw [Real.norm_eq_abs, sq_abs, Real.inner_apply]
  nlinarith

/-- `x ↦ x / 2` is not `3`-cocoercive on `ℝ`: at `x = 1`, `y = 0`. -/
example : ¬ IsCocoercive 3 (fun x : ℝ => x / 2) := by
  intro h
  have h10 := h 1 0
  norm_num [Real.inner_apply, Real.norm_eq_abs] at h10

/-! ### The Heaviside step and its maximal extension -/

/-- The Heaviside step: `{0}` for `x ≤ 0` and `{1}` for `x > 0`. -/
private def step (x : ℝ) : Set ℝ := {u | (x ≤ 0 ∧ u = 0) ∨ (0 < x ∧ u = 1)}

/-- The step with the whole interval `[0, 1]` at `0`. -/
private def fullStep (x : ℝ) : Set ℝ :=
  {u | (x < 0 ∧ u = 0) ∨ (x = 0 ∧ 0 ≤ u ∧ u ≤ 1) ∨ (0 < x ∧ u = 1)}

/-- The Heaviside step is monotone. -/
example : IsMonotone step := by
  rintro x u (⟨hx, rfl⟩ | ⟨hx, rfl⟩) y v (⟨hy, rfl⟩ | ⟨hy, rfl⟩) <;>
    simp only [Real.inner_apply] <;> nlinarith

/-- The Heaviside step is not maximally monotone: the pair `(0, 1)` is monotonically related to
its graph, but `1` is not its value at `0`. -/
example : ¬ IsMaximallyMonotone step := by
  rintro ⟨-, h⟩
  have h01 : (1 : ℝ) ∈ step 0 := h 0 1 (by
    rintro y v (⟨hy, rfl⟩ | ⟨hy, rfl⟩) <;> simp only [Real.inner_apply] <;> nlinarith)
  rcases h01 with ⟨-, h1⟩ | ⟨h0, -⟩
  · norm_num at h1
  · exact lt_irrefl _ h0

private theorem isMonotone_fullStep : IsMonotone fullStep := by
  rintro x u (⟨hx, rfl⟩ | ⟨rfl, hu0, hu1⟩ | ⟨hx, rfl⟩) y v
    (⟨hy, rfl⟩ | ⟨rfl, hv0, hv1⟩ | ⟨hy, rfl⟩) <;> simp only [Real.inner_apply] <;> nlinarith

/-- The step with `[0, 1]` at `0` is maximally monotone. -/
example : IsMaximallyMonotone fullStep := by
  refine ⟨isMonotone_fullStep, fun x u h => ?_⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 := @h (x / 2) 0 (Or.inl ⟨by linarith, rfl⟩)
    have h2 := @h (2 * x) 0 (Or.inl ⟨by linarith, rfl⟩)
    simp only [Real.inner_apply] at h1 h2
    exact Or.inl ⟨hx, by nlinarith⟩
  · have h1 := @h (-1) 0 (Or.inl ⟨by norm_num, rfl⟩)
    have h2 := @h 1 1 (Or.inr (Or.inr ⟨by norm_num, rfl⟩))
    simp only [Real.inner_apply] at h1 h2
    exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
  · have h1 := @h (x / 2) 1 (Or.inr (Or.inr ⟨by linarith, rfl⟩))
    have h2 := @h (2 * x) 1 (Or.inr (Or.inr ⟨by linarith, rfl⟩))
    simp only [Real.inner_apply] at h1 h2
    exact Or.inr (Or.inr ⟨hx, by nlinarith⟩)

/-- Through the characterization by maximality: the step with `[0, 1]` at `0` is a monotone
operator whose graph contains that of the Heaviside step and the pair `(0, 1 / 2)` besides, so
the Heaviside step is not maximally monotone. -/
example : ¬ IsMaximallyMonotone step := by
  rw [isMaximallyMonotone_iff_maximal]
  rintro ⟨-, hmax⟩
  have hle : step ≤ fullStep := by
    rintro x u (⟨hx, rfl⟩ | ⟨hx, rfl⟩)
    · rcases hx.lt_or_eq with hx | rfl
      · exact Or.inl ⟨hx, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, le_rfl, zero_le_one⟩)
    · exact Or.inr (Or.inr ⟨hx, rfl⟩)
  rcases hmax isMonotone_fullStep hle 0
      (show (1 / 2 : ℝ) ∈ fullStep 0 from Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)) with
    ⟨-, h⟩ | ⟨h, -⟩
  · norm_num at h
  · exact lt_irrefl _ h

/-! ### Ryu and Yin's rotation of the plane -/

/-- In the coordinates `(re z, im z)`, the map `z ↦ -i z` is `(x₁, x₂) ↦ (x₂, -x₁)`. -/
example (z : ℂ) : (-Complex.I * z).re = z.im ∧ (-Complex.I * z).im = -z.re := by
  simp

/-- The map `z ↦ {-i z}` of `ℂ` is maximally monotone. A pair `(x, u)` that is monotonically
related to the pair at `y = x + d`, with `d = u + i x`, has `-‖d‖ ^ 2 ≥ 0`. -/
example : IsMaximallyMonotone (fun z : ℂ => {-Complex.I * z}) := by
  refine ⟨fun x u hu y v hv => ?_, fun x u h => ?_⟩
  · rw [Set.mem_singleton_iff] at hu hv
    subst hu hv
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im]
    nlinarith
  · have hd := @h (x + (u + Complex.I * x)) (-Complex.I * (x + (u + Complex.I * x)))
      (Set.mem_singleton _)
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im] at hd
    rw [Set.mem_singleton_iff, Complex.ext_iff]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im]
    constructor <;> nlinarith [sq_nonneg (u.re - x.im), sq_nonneg (u.im + x.re)]

/-- The map `z ↦ {-i z}` of `ℂ` is not `μ`-strongly monotone for any `μ > 0`: at `x = 1`,
`y = 0`. -/
example {μ : ℝ} (hμ : 0 < μ) : ¬ IsStronglyMonotone μ (fun z : ℂ => {-Complex.I * z}) := by
  intro h
  have h10 := @h 1 (-Complex.I * 1) (Set.mem_singleton _) 0 (-Complex.I * 0)
    (Set.mem_singleton _)
  simp [Complex.inner] at h10
  linarith

/-- The map `z ↦ -i z` of `ℂ` is not `β`-cocoercive for any `β > 0`: at `x = 1`, `y = 0`. -/
example {β : ℝ} (hβ : 0 < β) : ¬ IsCocoercive β (fun z : ℂ => -Complex.I * z) := by
  intro h
  have h10 := h 1 0
  simp [Complex.inner] at h10
  linarith

end MathlibExtTest.Analysis.Convex.MonotoneOperator
