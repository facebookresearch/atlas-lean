/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Polynomial.BernsteinSubdivision
public import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Combination

/-!
# Bézier curves and the de Casteljau algorithm

A Bézier curve of degree `n` with control points `c 0, ..., c n` in a real vector space is
`t ↦ ∑ j ≤ n, B^n_j(t) • c j`, with Mathlib's Bernstein basis `bernsteinPolynomial ℝ n j`.
The de Casteljau algorithm evaluates it by repeated affine combinations
`(1 - t) • a + t • b` of neighboring points. The vector-valued statements reduce to the
real-coefficient theorems of `MathlibExt.RingTheory.Polynomial.BernsteinSubdivision` through
linear functionals.

Source: M. S. Floater, *An Introduction to Spline Theory*, lecture notes, University of Oslo
(draft of 21 March 2025): §1.6 (Bézier curves, eq. (1.9), endpoint and convex-hull
properties), §1.7 (eq. (1.10) and Theorems 1.6 and 1.7, stated there for real coefficients)
and §8.4 (subdivision).
-/

@[expose] public section

namespace MathlibExt.Interpolation.Bezier

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The Bézier curve of degree `n` with control points `c 0, ..., c n` in a real vector space,
in Bernstein form `∑_{j=0}^{n} B^n_j(t) • c j`, where `B^n_j(t) = (n choose j) t^j (1 - t)^(n - j)`
is `bernsteinPolynomial ℝ n j`. Points `c j` with `j > n` are not used; the curve is defined for
every real `t`. -/
noncomputable def curve (n : ℕ) (c : ℕ → V) (t : ℝ) : V :=
  ∑ j ∈ range (n + 1), (bernsteinPolynomial ℝ n j).eval t • c j

/-- The de Casteljau recurrence for control points in a real vector space: depth `0` gives
`c 0`, and depth `n + 1` is the affine combination
`(1 - t) • deCasteljau t c n + t • deCasteljau t (fun j => c (j + 1)) n`. The point `c^r_i` of
the de Casteljau triangle at `t` is `deCasteljau t (fun j => c (i + j)) r`. Depth `n` uses only
`c 0, ..., c n`. It is defined for every real `t`; each step is a convex combination when
`t ∈ [0,1]`. -/
noncomputable def deCasteljau (t : ℝ) (c : ℕ → V) : ℕ → V
  | 0 => c 0
  | n + 1 => (1 - t) • deCasteljau t c n + t • deCasteljau t (fun j => c (j + 1)) n

/-- Linear maps commute with the de Casteljau recurrence:
`f (deCasteljau t c n) = deCasteljau t (f ∘ c) n`. -/
theorem deCasteljau_map (f : V →ₗ[ℝ] W) (t : ℝ) (c : ℕ → V) (n : ℕ) :
    f (deCasteljau t c n) = deCasteljau t (fun j => f (c j)) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [deCasteljau, map_add, map_smul, ih]

/-- For real control points the recurrence is the real-coefficient recurrence
`bernsteinPolynomial.deCasteljau` of `MathlibExt.RingTheory.Polynomial.BernsteinSubdivision`. -/
theorem deCasteljau_real (t : ℝ) (c : ℕ → ℝ) (n : ℕ) :
    deCasteljau t c n = bernsteinPolynomial.deCasteljau t c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [deCasteljau, bernsteinPolynomial.deCasteljau, smul_eq_mul, ih]

/-- Linear maps commute with Bézier curves: `f (curve n c t) = curve n (f ∘ c) t`. -/
theorem curve_map (f : V →ₗ[ℝ] W) (n : ℕ) (c : ℕ → V) (t : ℝ) :
    f (curve n c t) = curve n (fun j => f (c j)) t := by
  simp only [curve, map_sum, map_smul]

/-- **De Casteljau evaluation.** For control points `c 0, ..., c n` in a real vector space and
every real `t`, the last point `c^n_0` of the de Casteljau triangle is the point at `t` of the
Bézier curve of degree `n`. Applied to `fun j => c (i + j)`, it says that `c^r_i` is the point at
`t` of the Bézier curve of `c i, ..., c (i + r)`. These are the vector-valued forms of Floater's
Theorems 1.6 and 1.7, which are stated for real coefficients. -/
theorem deCasteljau_eq_curve (t : ℝ) (c : ℕ → V) (n : ℕ) :
    deCasteljau t c n = curve n c t := by
  have h : ∀ φ : Module.Dual ℝ V, φ (deCasteljau t c n) = φ (curve n c t) := by
    intro φ
    have e1 := deCasteljau_map φ t c n
    have e2 := curve_map φ n c t
    have e3 := deCasteljau_real t (fun j => φ (c j)) n
    rw [e1, e2, e3, bernsteinPolynomial.deCasteljau_eq_sum]
    simp only [curve]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
  have h0 : ∀ φ : Module.Dual ℝ V, φ (deCasteljau t c n - curve n c t) = 0 := by
    intro φ
    rw [map_sub, h φ, sub_self]
  have hz := (Module.forall_dual_apply_eq_zero_iff ℝ _).mp h0
  exact sub_eq_zero.mp hz

/-- **Endpoint property at `0`.** A Bézier curve passes through its first control point at
`t = 0`. -/
theorem curve_zero (n : ℕ) (c : ℕ → V) : curve n c 0 = c 0 := by
  simp only [curve, bernsteinPolynomial.eval_at_0]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

/-- **Endpoint property at `1`.** A Bézier curve of degree `n` passes through its last control
point `c n` at `t = 1`; for `n = 0` both endpoints are `c 0`. -/
theorem curve_one (n : ℕ) (c : ℕ → V) : curve n c 1 = c n := by
  simp only [curve, bernsteinPolynomial.eval_at_1]
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

/-- **Convex-hull property.** For `t ∈ [0,1]`, the point at `t` of the Bézier curve of degree
`n` lies in the convex hull of its control points `c 0, ..., c n`. This theorem does not cover
`t` outside `[0,1]`; there, for `n ≥ 1`, some Bernstein weights are negative and the property
can fail (for example `n = 1`, `c 0 = 0`, `c 1 = 1` in `ℝ`, `t = 2` gives the point `2`). -/
theorem curve_mem_convexHull {t : ℝ} (ht : t ∈ Set.Icc 0 1) (n : ℕ) (c : ℕ → V) :
    curve n c t ∈ convexHull ℝ (c '' Set.Iic n) := by
  simp only [curve]
  apply (convex_convexHull ℝ _).sum_mem
  · intro j _
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    simp only [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_natCast, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _)) (pow_nonneg ht1 _)
  · have h := congrArg ⇑(Polynomial.evalRingHom t) (bernsteinPolynomial.sum ℝ n)
    simpa [map_sum] using h
  · intro j hj
    have hj' : c j ∈ c '' Set.Iic n :=
      ⟨j, Set.mem_Iic.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), rfl⟩
    exact subset_convexHull ℝ _ hj'

/-- **Subdivision, left part.** The diagonal `c^0_0, c^1_0, ..., c^n_0` of the de Casteljau
triangle at `s` is the control polygon of `t ↦ p (s * t)`, where `p` is the Bézier curve of
`c 0, ..., c n`. The identity holds for all real `s` and `t`; for `s ∈ (0,1)` and `t ∈ [0,1]` it
describes the part of `p` over `[0, s]`. -/
theorem curve_deCasteljau_left (s t : ℝ) (c : ℕ → V) (n : ℕ) :
    curve n (fun j => deCasteljau s c j) t = curve n c (s * t) := by
  have h : ∀ φ : Module.Dual ℝ V,
      φ (curve n (fun j => deCasteljau s c j) t) = φ (curve n c (s * t)) := by
    intro φ
    rw [← deCasteljau_eq_curve t (fun j => deCasteljau s c j) n,
      ← deCasteljau_eq_curve (s * t) c n]
    rw [deCasteljau_map φ t _ n, deCasteljau_map φ (s * t) c n]
    rw [deCasteljau_real t _ n, deCasteljau_real (s * t) _ n]
    have inner : ∀ j, φ (deCasteljau s c j) =
        bernsteinPolynomial.deCasteljau s (fun i => φ (c i)) j := by
      intro j
      rw [deCasteljau_map φ s c j, deCasteljau_real s _ j]
    simp only [inner]
    have hL := bernsteinPolynomial.deCasteljau_left s t (fun i => φ (c i)) n
    rwa [mul_comm t s] at hL
  have h0 : ∀ φ : Module.Dual ℝ V,
      φ (curve n (fun j => deCasteljau s c j) t - curve n c (s * t)) = 0 := by
    intro φ
    rw [map_sub, h φ, sub_self]
  have hz := (Module.forall_dual_apply_eq_zero_iff ℝ _).mp h0
  exact sub_eq_zero.mp hz

/-- **Subdivision, right part.** The edge `c^n_0, c^(n-1)_1, ..., c^0_n` of the de Casteljau
triangle at `s`, whose `j`-th point is `deCasteljau s (fun i => c (i + j)) (n - j)`, is the
control polygon of `t ↦ p (s + (1 - s) * t)`, where `p` is the Bézier curve of `c 0, ..., c n`.
The identity holds for all real `s` and `t`; for `s ∈ (0,1)` and `t ∈ [0,1]` it describes the
part of `p` over `[s, 1]`. -/
theorem curve_deCasteljau_right (s t : ℝ) (c : ℕ → V) (n : ℕ) :
    curve n (fun j => deCasteljau s (fun i => c (i + j)) (n - j)) t =
      curve n c (s + (1 - s) * t) := by
  have h : ∀ φ : Module.Dual ℝ V,
      φ (curve n (fun j => deCasteljau s (fun i => c (i + j)) (n - j)) t) =
        φ (curve n c (s + (1 - s) * t)) := by
    intro φ
    rw [← deCasteljau_eq_curve t (fun j => deCasteljau s (fun i => c (i + j)) (n - j)) n,
      ← deCasteljau_eq_curve (s + (1 - s) * t) c n]
    rw [deCasteljau_map φ t _ n, deCasteljau_map φ (s + (1 - s) * t) c n]
    rw [deCasteljau_real t _ n, deCasteljau_real (s + (1 - s) * t) _ n]
    have inner : ∀ j, φ (deCasteljau s (fun i => c (i + j)) (n - j)) =
        bernsteinPolynomial.deCasteljau s (fun i => φ (c (i + j))) (n - j) := by
      intro j
      rw [deCasteljau_map φ s _ (n - j), deCasteljau_real s _ (n - j)]
    simp only [inner]
    exact bernsteinPolynomial.deCasteljau_right s t (fun i => φ (c i)) n
  have h0 : ∀ φ : Module.Dual ℝ V,
      φ (curve n (fun j => deCasteljau s (fun i => c (i + j)) (n - j)) t -
        curve n c (s + (1 - s) * t)) = 0 := by
    intro φ
    rw [map_sub, h φ, sub_self]
  have hz := (Module.forall_dual_apply_eq_zero_iff ℝ _).mp h0
  exact sub_eq_zero.mp hz

end MathlibExt.Interpolation.Bezier
