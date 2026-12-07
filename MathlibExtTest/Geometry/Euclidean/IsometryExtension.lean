/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.IsometryExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tests for the extension of distance-preserving maps to isometries

These examples extend a map of the plane preserving distances on the unit ball to a unique
isometry, show that two bijective isometries of the plane agreeing on a ball are equal, extend a
map from the real line to `EuclideanSpace ℝ (Fin 1)` preserving distances on an open interval,
and extend a map preserving the distances between the vertices of a triangle.
-/

@[expose] public section

open Metric Module Set

namespace MathlibExtTest.Geometry.Euclidean.IsometryExtension

local notation "E²" => EuclideanSpace ℝ (Fin 2)

-- A map preserving distances on the open unit ball extends to a unique isometry of the plane.
example (φ : E² → E²) (hφ : ∀ x ∈ ball (0 : E²) 1, ∀ y ∈ ball (0 : E²) 1,
    dist (φ x) (φ y) = dist x y) :
    ∃! e : E² ≃ᵢ E², EqOn e φ (ball 0 1) :=
  IsometryEquiv.existsUnique_eqOn_of_isOpen rfl isOpen_ball ⟨0, mem_ball_self one_pos⟩ hφ

-- Two bijective isometries of the plane agreeing on a ball are equal.
example (e e' : E² ≃ᵢ E²) (x : E²) {r : ℝ} (hr : 0 < r) (h : EqOn e e' (ball x r)) : e = e' := by
  obtain ⟨e₀, -, huniq⟩ := IsometryEquiv.existsUnique_eqOn_of_isOpen (φ := e) rfl isOpen_ball
    ⟨x, mem_ball_self hr⟩ fun a _ b _ ↦ e.dist_eq a b
  exact (huniq e fun _ _ ↦ rfl).trans (huniq e' fun _ hy ↦ (h hy).symm).symm

-- A map from the real line to `EuclideanSpace ℝ (Fin 1)` preserving distances on `(0, 1)` agrees
-- there with an affine isometry.
example (φ : ℝ → EuclideanSpace ℝ (Fin 1))
    (hφ : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, dist (φ x) (φ y) = dist x y) :
    ∃! e : ℝ ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 1), EqOn e φ (Ioo 0 1) :=
  AffineIsometryEquiv.existsUnique_eqOn_of_isOpen (by simp) isOpen_Ioo
    ⟨1 / 2, by norm_num, by norm_num⟩ hφ

-- Uniqueness among bijective isometries, for a spanning set: the three vertices of a triangle.
example (φ : E² → E²) (a b c : E²) (habc : affineSpan ℝ {a, b, c} = ⊤)
    (hφ : ∀ x ∈ ({a, b, c} : Set E²), ∀ y ∈ ({a, b, c} : Set E²), dist (φ x) (φ y) = dist x y) :
    ∃! e : E² ≃ᵢ E², EqOn e φ {a, b, c} :=
  IsometryEquiv.existsUnique_eqOn_of_affineSpan_eq_top rfl habc hφ

-- Polarization.
example (φ : E² → E²) (x₀ x y : E²) (h₀ : dist (φ x) (φ x₀) = dist x x₀)
    (h₁ : dist (φ y) (φ x₀) = dist y x₀) (h₂ : dist (φ x) (φ y) = dist x y) :
    inner ℝ (φ x - φ x₀) (φ y - φ x₀) = inner ℝ (x - x₀) (y - x₀) :=
  inner_sub_sub_eq_of_dist_eq h₀ h₁ h₂

end MathlibExtTest.Geometry.Euclidean.IsometryExtension
