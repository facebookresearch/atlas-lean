/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings

import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Tests for Riemannian metrics from smooth pairings of sections

These examples build a metric on the tangent bundle from smooth pairings of vector fields, use the
local pairing statement, rescale an existing metric by a positive smooth function, and check both
directions of the criterion.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace MathlibExtTest.Geometry.Manifold.Riemannian.MetricOfSmoothPairings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

-- On the tangent bundle: smooth pairings of global vector fields give a smooth metric with the
-- same inner products.
example (g : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hsymm : ∀ x v w, g x v w = g x w v) (hpos : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hg : ∀ X Y : Cₛ^∞⟮I; E, TangentSpace I⟯, CMDiff ∞ (fun x ↦ g x (X x) (Y x))) :
    ∃ g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∀ x v w, g'.inner x v w = g x v w :=
  ⟨.ofContMDiffPairing g hsymm hpos hg, fun _ _ _ ↦ by simp⟩

-- The same hypothesis gives smooth pairings of vector fields defined on an open set.
example (g : ∀ x : M, LinearMap.BilinForm ℝ (TangentSpace I x))
    (hg : ∀ X Y : Cₛ^∞⟮I; E, TangentSpace I⟯, CMDiff ∞ (fun x ↦ g x (X x) (Y x)))
    {U : Set M} (hU : IsOpen U) {X Y : (x : M) → TangentSpace I x}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (fun x ↦ g x (X x) (Y x)) :=
  contMDiffOn_pairing_of_forall_contMDiffSection hg hU hX hY

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞} [ContMDiffVectorBundle n F V I]

-- A metric multiplied by a positive `C^n` function is again a `C^n` metric.
example (g : ContMDiffRiemannianMetric I n F V) (f : C^n⟮I, M; 𝓘(ℝ), ℝ⟯) (hf : ∀ x, 0 < f x) :
    ∃ g' : ContMDiffRiemannianMetric I n F V,
      ∀ x v w, g'.inner x v w = f x * g.inner x v w := by
  refine ⟨.ofContMDiffPairing (fun x ↦ f x • (g.inner x).toLinearMap₁₂) (fun x v w ↦ ?_)
    (fun x v hv ↦ ?_) (fun X Y ↦ ?_), fun x v w ↦ by simp⟩
  · simp [g.symm x v w]
  · simpa using mul_pos (hf x) (g.pos x v hv)
  · refine (f.contMDiff.mul (g.contMDiff_inner_apply X.contMDiff Y.contMDiff)).congr fun x ↦ ?_
    simp

-- Conversely, the inner products of a `C^n` metric pair `C^n` sections into `C^n` functions.
example (g : ContMDiffRiemannianMetric I n F V) (X Y : Cₛ^n⟮I; F, V⟯) :
    CMDiff n (fun x ↦ g.inner x (X x) (Y x)) :=
  ((exists_contMDiffRiemannianMetric_inner_eq_iff
    (fun x ↦ (g.inner x).toLinearMap₁₂)).1 ⟨g, fun _ _ _ ↦ rfl⟩).2.2 X Y

-- The criterion, read from right to left, also builds the metric.
example (g : ∀ x, LinearMap.BilinForm ℝ (V x)) (hsymm : ∀ x v w, g x v w = g x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hg : ∀ X Y : Cₛ^n⟮I; F, V⟯, CMDiff n (fun x ↦ g x (X x) (Y x))) :
    ∃ g' : ContMDiffRiemannianMetric I n F V, ∀ x v w, g'.inner x v w = g x v w :=
  (exists_contMDiffRiemannianMetric_inner_eq_iff g).2 ⟨hsymm, hpos, hg⟩

-- Continuous metrics (`n = 0`) from continuous pairings of continuous sections.
example [ContMDiffVectorBundle (0 : ℕ∞) F V I] (g : ∀ x, LinearMap.BilinForm ℝ (V x))
    (hsymm : ∀ x v w, g x v w = g x w v) (hpos : ∀ x v, v ≠ 0 → 0 < g x v v)
    (hg : ∀ X Y : Cₛ^(0 : ℕ∞)⟮I; F, V⟯, CMDiff (0 : ℕ∞) (fun x ↦ g x (X x) (Y x))) :
    Nonempty (ContMDiffRiemannianMetric I (0 : ℕ∞) F V) :=
  ⟨.ofContMDiffPairing g hsymm hpos hg⟩

-- Inner products of analytic sections for an analytic metric are analytic.
example (g : ContMDiffRiemannianMetric I ω F V) {X Y : (x : M) → V x} (hX : CMDiff ω (T% X))
    (hY : CMDiff ω (T% Y)) : CMDiff ω (fun x ↦ g.inner x (X x) (Y x)) :=
  g.contMDiff_inner_apply hX hY

end MathlibExtTest.Geometry.Manifold.Riemannian.MetricOfSmoothPairings
