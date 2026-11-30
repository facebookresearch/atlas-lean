/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomialPrincipalIdeals

/-! # Tests for principal ideals of locally integer polynomial functions -/

open MetaMathlibExt Polynomial

-- At 2 the first two interval factors have values 5 and 37. The truncated
-- tail generators therefore have values 185, 37 and 1, ruling out reverse divisibility.
example :
    let U : Set ℤ := Set.univ
    let p : lipSubring U := polynomialToLIP U (1 + X ^ 2)
    let q : lipSubring U := polynomialToLIP U (1 + ((X + 1) * X * (X - 1)) ^ 2)
    Ideal.span ({q * p} : Set (lipSubring U)) < Ideal.span {q} ∧
      Ideal.span ({q} : Set (lipSubring U)) < Ideal.span {1} := by
  intro U p q
  let x : U := ⟨2, Set.mem_univ _⟩
  let e := (Pi.evalRingHom (fun _ : U => ℤ) x).comp (lipSubring U).subtype
  have hp : e p = 5 := by
    change (polynomialToLIP U (1 + X ^ 2) : U → ℤ) x = 5
    rw [polynomialToLIP_apply]
    norm_num [x]
  have hq : e q = 37 := by
    change (polynomialToLIP U (1 + ((X + 1) * X * (X - 1)) ^ 2) : U → ℤ) x = 37
    rw [polynomialToLIP_apply]
    norm_num [x]
  constructor
  · rw [lt_iff_le_not_ge, Ideal.span_singleton_le_span_singleton,
      Ideal.span_singleton_le_span_singleton]
    refine ⟨⟨p, rfl⟩, fun h => ?_⟩
    have hdvd := map_dvd e h
    rw [map_mul, hq, hp] at hdvd
    norm_num at hdvd
  · simp only [lt_iff_le_not_ge, Ideal.span_singleton_le_span_singleton, one_dvd, true_and]
    intro h
    have hdvd := map_dvd e h
    rw [hq, map_one] at hdvd
    norm_num at hdvd

-- The public theorem also compares nonconsecutive ideals in the infinite chain.
example :
    ∃ g : ℕ → lipSubring (Set.univ : Set ℤ),
      Ideal.span ({g 0} : Set (lipSubring Set.univ)) < Ideal.span {g 2} := by
  obtain ⟨g, hg⟩ := exists_strictMono_principal_ideals (Set.infinite_univ (α := ℤ))
  exact ⟨g, hg (by decide : 0 < 2)⟩
