/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineEhrhartClspanSubsetClspanPBasisZero
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the CL-span bound

Even- and odd-degree examples have two quadratic canonical-line factors and nonnegative
h-star coefficients. A quadratic with a larger parameter fails the SNN hypothesis.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Theorem 4.
-/

namespace MathlibExtTest.Combinatorics.CanonicalLineEhrhartClspanSubsetClspanPBasisZero

open Polynomial MetaMathlibExt

noncomputable section

private def evenPolynomial : Polynomial ℂ := (X ^ 2 + X + C (1 / 2)) ^ 2

private def oddPolynomial : Polynomial ℂ := (2 * X + 1) * evenPolynomial

private theorem even_degree : evenPolynomial.natDegree = 4 := by
  unfold evenPolynomial
  compute_degree!

private theorem odd_degree : oddPolynomial.natDegree = 5 := by
  unfold oddPolynomial evenPolynomial
  compute_degree!

private theorem even_ne_zero : evenPolynomial ≠ 0 := by
  intro h
  have hd := even_degree
  simp [h] at hd

private theorem even_cl : IsCL evenPolynomial := by
  refine ⟨1, [1 / 2, 1 / 2], ?_⟩
  rw [IsCLWithParameters, even_degree, ite_eq_left (by decide : Even 4)]
  norm_num [clQuadraticProduct, evenPolynomial, pow_two]

private theorem even_snn : IsSNN evenPolynomial := by
  refine ⟨even_ne_zero, ?_⟩
  intro i hi
  rw [even_degree] at hi
  interval_cases i <;> simp only [hStarCoeff, even_degree] <;>
    norm_num [evenPolynomial, Finset.sum_range_succ, Nat.choose]

private theorem odd_cl : IsCL oddPolynomial := by
  refine ⟨1, [1 / 2, 1 / 2], ?_⟩
  rw [IsCLWithParameters, odd_degree, ite_eq_right (by decide : ¬Even 5)]
  norm_num [clQuadraticProduct, oddPolynomial, evenPolynomial, pow_two]

private theorem odd_snn : IsSNN oddPolynomial :=
  two_mul_X_add_one_preserves_snn evenPolynomial even_snn

example : clspan evenPolynomial ⊆ clspan (pBasis 4 0) := by
  simpa only [even_degree] using
    clspan_subset_clspan_pBasis_zero evenPolynomial even_cl even_snn

example : clspan oddPolynomial ⊆ clspan (pBasis 5 0) := by
  simpa only [odd_degree] using
    clspan_subset_clspan_pBasis_zero oddPolynomial odd_cl odd_snn

example : (⟨-(1 / 2), 1 / 2⟩ : ℂ) ∈ clspan evenPolynomial := by
  apply subset_convexHull ℝ _
  refine ⟨(mem_roots even_ne_zero).mpr ?_, rfl⟩
  change evenPolynomial.eval ⟨-(1 / 2), 1 / 2⟩ = 0
  apply Complex.ext <;> norm_num [evenPolynomial, pow_two, Complex.mul_re, Complex.mul_im]

example : ¬IsSNN (X ^ 2 + X + C (2 : ℂ)) := by
  have hd : (X ^ 2 + X + C (2 : ℂ)).natDegree = 2 := by compute_degree!
  intro h
  have hc := (h.2 1 (by omega)).1
  norm_num [hStarCoeff, hd, Finset.sum_range_succ, Nat.choose] at hc

example : clspan (C (3 : ℂ)) ⊆ clspan (pBasis 0 0) := by
  have hcl : IsCL (C (3 : ℂ)) :=
    ⟨3, [], by norm_num [IsCLWithParameters, clQuadraticProduct]⟩
  have hsnn : IsSNN (C (3 : ℂ)) := by
    refine ⟨by simp, ?_⟩
    intro i hi
    have hi' : i = 0 := by simpa using hi
    subst i
    norm_num [hStarCoeff]
  simpa only [natDegree_C] using clspan_subset_clspan_pBasis_zero _ hcl hsnn

example : clspan (C (2 : ℂ) * (2 * X + 1) : Polynomial ℂ) ⊆ clspan (pBasis 1 0) := by
  have hd : (C (2 : ℂ) * (2 * X + 1) : Polynomial ℂ).natDegree = 1 := by compute_degree!
  have hcl : IsCL (C (2 : ℂ) * (2 * X + 1) : Polynomial ℂ) :=
    ⟨2, [], by norm_num [IsCLWithParameters, clQuadraticProduct, hd]⟩
  have hsnn : IsSNN (C (2 : ℂ) * (2 * X + 1) : Polynomial ℂ) := by
    refine ⟨?_, ?_⟩
    · intro h
      simp [h] at hd
    · intro i hi
      rw [hd] at hi
      interval_cases i <;> norm_num [hStarCoeff, hd, Finset.sum_range_succ, Nat.choose]
  simpa only [hd] using clspan_subset_clspan_pBasis_zero _ hcl hsnn

end

end MathlibExtTest.Combinatorics.CanonicalLineEhrhartClspanSubsetClspanPBasisZero
