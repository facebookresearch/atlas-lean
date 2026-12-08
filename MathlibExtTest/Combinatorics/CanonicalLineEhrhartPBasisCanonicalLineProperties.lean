/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CanonicalLineEhrhartPBasisCanonicalLineProperties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for symmetric basis polynomials on the canonical line

Central and paired quartics test growth, the root criterion, and CL-span containment.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Lemma 3.
-/

namespace MathlibExtTest.Combinatorics.CanonicalLineEhrhartPBasisCanonicalLineProperties

open MetaMathlibExt Polynomial Filter
open scoped Topology

public noncomputable section

example : Tendsto (fun t : ℝ => (t ^ 2 + 1 / 4) * (t ^ 2 + 9 / 4)) atTop atTop := by
  convert (pBasis_canonicalLine_properties 4 2 (by decide) (by decide)).1 using 1
  ext t
  norm_num [pBasis, bBasis, eval_prod, Finset.prod_range_succ,
    Complex.mul_re, Complex.mul_im]
  ring

example : Tendsto (fun t : ℝ => 2 * (t ^ 2 + 1 / 4) * (t ^ 2 - 15 / 4)) atTop atTop := by
  convert (pBasis_canonicalLine_properties 4 1 (by decide) (by decide)).1 using 1
  ext t
  norm_num [pBasis, bBasis, eval_prod, Finset.prod_range_succ,
    Complex.mul_re, Complex.mul_im]
  ring

private lemma paired_quartic_root (t : ℝ) :
    (pBasis 4 1).eval ((t : ℂ) * Complex.I - 1 / 2) = 0 ↔ t ^ 2 = 15 / 4 := by
  rw [(pBasis_canonicalLine_properties 4 1 (by decide) (by decide)).2.1 (by decide) t]
  norm_num [Finset.prod_range_succ]
  constructor
  · rintro ⟨r, hr⟩
    have hre := congrArg Complex.re hr
    norm_num [Complex.mul_re, Complex.mul_im] at hre
    nlinarith
  · intro ht
    refine ⟨-4 * t, ?_⟩
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
    · nlinarith
    · ring

public theorem paired_quartic_positive_root :
    (pBasis 4 1).eval (((Real.sqrt 15 / 2 : ℝ) : ℂ) * Complex.I - 1 / 2) = 0 := by
  apply (paired_quartic_root _).mpr
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]

example : (((Real.sqrt 15 / 2 : ℝ) : ℂ) * Complex.I - 1 / 2) ∈ clspan (pBasis 4 0) := by
  apply (pBasis_canonicalLine_properties 4 1 (by decide) (by decide)).2.2 (by decide)
  apply subset_convexHull ℝ _
  refine ⟨(mem_roots ?_).mpr ((paired_quartic_root _).mpr ?_), ?_⟩
  · intro h
    have heval := congrArg (fun p : ℂ[X] => p.eval 1) h
    norm_num [pBasis, bBasis, eval_prod, Finset.prod_range_succ] at heval
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 15)]
  · simp [canonicalLine]

end

end MathlibExtTest.Combinatorics.CanonicalLineEhrhartPBasisCanonicalLineProperties
