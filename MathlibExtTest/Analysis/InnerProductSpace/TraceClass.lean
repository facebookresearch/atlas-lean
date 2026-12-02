/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.TraceClass

/-! # Boundary cases for Hilbert-space trace and trace mass -/

open scoped ENNReal InnerProductSpace lp
open InnerProductSpace

noncomputable section

-- The zero Hilbert space really has an empty basis: even the identity has mass and trace zero.
private abbrev EmptySpace := ℓ²(Empty, ℂ)
private def emptyBasis : HilbertBasis Empty ℂ EmptySpace := .ofRepr (.refl ℂ _)

example : emptyBasis.traceMass (1 : EmptySpace →L[ℂ] EmptySpace) = 0 := by
  simp [HilbertBasis.traceMass]

example : (1 : EmptySpace →L[ℂ] EmptySpace).IsTraceClass := by
  apply emptyBasis.isTraceClass_of_traceMass_lt_top
  simp [HilbertBasis.traceMass]

example : emptyBasis.basisTrace (1 : EmptySpace →L[ℂ] EmptySpace) .of_finite = 0 := by
  simp [HilbertBasis.basisTrace]

-- Uncountably many coordinates: the identity has infinite mass, not the default real tsum zero.
private abbrev LargeSpace := ℓ²(ℝ, ℂ)
private def largeBasis : HilbertBasis ℝ ℂ LargeSpace := .ofRepr (.refl ℂ _)

example : largeBasis.traceMass 1 = ∞ := largeBasis.traceMass_one_of_infinite

example : ¬ (1 : LargeSpace →L[ℂ] LargeSpace).IsTraceClass := by
  intro h
  let _ := ContinuousLinearMap.isTraceClass_one_iff.mp h
  let _ := largeBasis.orthonormal.linearIndependent.finite
  exact not_finite ℝ

-- For a complex scalar, reversing the two inner arguments would return `-I` instead of `I`.
private def scalarBasis : HilbertBasis Unit ℂ ℂ :=
  (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis

example : scalarBasis.basisTrace (Complex.I • (1 : ℂ →L[ℂ] ℂ)) .of_finite = Complex.I := by
  simp [HilbertBasis.basisTrace, scalarBasis]

-- The negative identity has mass one on the complex line, not the clipped real diagonal zero.
example : scalarBasis.traceMass (-1 : ℂ →L[ℂ] ℂ) = 1 := by
  simp [HilbertBasis.traceMass, scalarBasis, inner_self_eq_norm_sq_to_K]

-- A non-self-adjoint rank-one operator can have trace zero and strictly positive mass.
private def e (r : ℝ) : LargeSpace := largeBasis r

example : largeBasis.basisTrace (rankOne ℂ (e 0) (e 1))
    (largeBasis.summable_norm_diagonal_rankOne _ _) = 0 := by
  rw [largeBasis.basisTrace_rankOne]
  exact largeBasis.orthonormal.2 (one_ne_zero : (1 : ℝ) ≠ 0)

example : largeBasis.traceMass (rankOne ℂ (e 0) (e 1)) = 1 := by
  simp [largeBasis.traceMass_rankOne, e, largeBasis.orthonormal.1]
