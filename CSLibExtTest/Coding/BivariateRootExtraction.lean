/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BivariateRootExtraction
import Mathlib.Algebra.Field.ZMod

/-!
# A genuine and a spurious root of the same reduction

For $Q=Y(XY-1)$, zero is a polynomial root. Modulo an irreducible quartic the class of $X$
is invertible, so its inverse also appears as a field root. Its polynomial representative
cannot be an inverse of $X$ in the original polynomial ring.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

open Cslib.CodingTheory.BivariateRootExtraction Polynomial AdjoinRoot
open scoped Polynomial.Bivariate

namespace BivariateRootExtractionTest

private abbrev K := ZMod 2
private noncomputable def Q : K[X][Y] := Y * (C (X : K[X]) * Y - 1)

example : ∃ (g : K[X]) (hm : g.Monic) (hi : Irreducible g),
    letI : Fact (Irreducible g) := ⟨hi⟩
    g.natDegree = 4 ∧ 0 ∈ rootsFromModulus g hm Q ∧
      ∃ P, P ∈ candidates g hm Q ∧ P ∉ rootsFromModulus g hm Q := by
  classical
  obtain ⟨g, hm, hi, hd⟩ := exists_modulus K 3
  refine ⟨g, hm, hi, hd, ?_⟩
  let : Fact (Irreducible g) := ⟨hi⟩
  let z := mk g (X : K[X])
  have hz : z ≠ 0 := mk_ne_zero_of_natDegree_lt hm X_ne_zero (by rw [natDegree_X, hd]; decide)
  have hmap : Q.map (mk g) = X * (C z * X - 1) := by simp [Q, z]
  have hne : Q.map (mk g) ≠ 0 := by
    rw [hmap]; apply mul_ne_zero X_ne_zero
    intro he
    have hh := congrArg (fun H : (AdjoinRoot g)[X] ↦ H.coeff 0) he
    simp at hh
  have hcan (b : AdjoinRoot g) (hb : (Q.map (mk g)).IsRoot b) :
      modByMonicHom hm b ∈ candidates g hm Q := by
    simp only [candidates, Finset.mem_image, Multiset.mem_toFinset, mem_roots hne]
    exact ⟨b, hb, rfl⟩
  have hzero := hcan 0 (by simp [IsRoot, hmap])
  constructor
  · refine Finset.mem_filter.mpr ⟨by simpa using hzero, dvd_iff_isRoot.mpr ?_⟩
    simp [Q, IsRoot]
  · let P := modByMonicHom hm z⁻¹
    refine ⟨P, hcan _ (by simp [IsRoot, hmap, hz]), ?_⟩
    have hP : P ≠ 0 := by
      intro he
      have hh := mk_leftInverse hm z⁻¹
      change mk g P = z⁻¹ at hh
      rw [he, map_zero] at hh
      exact (inv_ne_zero hz) hh.symm
    intro h
    have hh := (dvd_iff_isRoot.mp (Finset.mem_filter.mp h).2).eq_zero
    simp only [Q, eval_mul, eval_X, eval_sub, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hh
    have he := congrArg (eval (0 : K)) (hh.resolve_left hP)
    simp at he

end BivariateRootExtractionTest
