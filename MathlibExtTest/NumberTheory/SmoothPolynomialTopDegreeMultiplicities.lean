/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmoothPolynomialTopDegreeMultiplicities

open Finset

-- A monic quadratic over the field of three elements is encoded by its two lower coefficients.
-- A monic quartic is encoded by its four lower coefficients, in descending degree.
example :
    let field := range 3
    let quadratics := field ×ˢ field
    let linePairs := quadratics.image fun ab ↦ ((ab.1 + ab.2) % 3, (ab.1 * ab.2) % 3)
    let irreducibles := quadratics.filter fun ab ↦
      ∀ x ∈ field, (x ^ 2 + ab.1 * x + ab.2) % 3 ≠ 0
    let product := fun (a b : ℕ × ℕ) ↦
      ((a.1 + b.1) % 3, (a.2 + a.1 * b.1 + b.2) % 3, (a.1 * b.2 + a.2 * b.1) % 3,
        (a.2 * b.2) % 3)
    let split := (linePairs ×ˢ linePairs).image fun ab ↦ product ab.1 ab.2
    let single := (irreducibles ×ˢ linePairs).image fun ab ↦ product ab.1 ab.2
    let square := irreducibles.image fun a ↦ product a a
    let mixed := irreducibles.offDiag.image fun ab ↦ product ab.1 ab.2
    (split.card, single.card, square.card, mixed.card) = (15, 18, 3, 3) ∧
      (single ∪ square ∪ mixed).card = 24 ∧ single.card + square.card + 2 * mixed.card = 27 := by
  decide +kernel
