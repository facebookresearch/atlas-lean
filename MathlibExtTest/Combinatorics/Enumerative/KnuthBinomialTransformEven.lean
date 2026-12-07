/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformEven

/-! # Two specializations of the even-index central binomial transform -/

open Finset MetaMathlibExt
open scoped BigOperators

private noncomputable def shiftedTerm (a : ℂ) (d : ℕ) (v : ℂ) : ℂ :=
  a / 2 ^ d * gammaBinom (2 * d + v) ((2 * d + v) / 2) *
    (gammaBinom (d + v) (v / 2))⁻¹

private noncomputable def evenTerm (d : ℕ) (v : ℂ) : ℂ :=
  1 / 2 ^ d * gammaBinom d ((d : ℂ) / 2) *
    (gammaBinom ((d + v) / 2) (v / 2))⁻¹

-- (1+t)² = 1+2t+t²: both even endpoints survive; the nonzero 2t does not.
example (v : ℂ) (hv : -1 < v.re) :
    shiftedTerm 1 2 v = evenTerm 0 v + evenTerm 2 v := by
  let g : ℕ → ℂ := fun k => if k = 1 then 2 else 1
  have h02 : Icc (0 : ℕ) 2 = {0, 1, 2} := by decide
  have hP (t : ℂ) : ∑ k ∈ Icc 2 2, (1 : ℂ) * (1 + t) ^ k =
      ∑ k ∈ Icc 0 2, g k * t ^ k := by
    rw [Icc_self, sum_singleton, h02]
    simp [g, sum_insert]
    ring
  have h := sum_gammaBinom_of_binomial_poly_identity_q_even 2 2 0 2
    (fun _ => 1) g (fun k => k) (fun k => k) hP
    (fun j _ => ⟨j, by omega⟩) (fun j _ => ⟨j, by omega⟩) v hv
  rw [Icc_self, sum_singleton,
    show Icc ((0 + 1) / 2 : ℕ) (2 / 2) = {0, 1} by decide] at h
  simpa [shiftedTerm, evenTerm, g, sum_insert] using h

-- (1+t)−1 = t: the source sum is nonempty; [1,1] has no even index.
example (v : ℂ) (hv : -1 < v.re) :
    shiftedTerm (-1) 0 v + shiftedTerm 1 1 v = 0 := by
  let f : ℕ → ℂ := fun k => if k = 0 then -1 else 1
  have h01 : Icc (0 : ℕ) 1 = {0, 1} := by decide
  have hP (t : ℂ) : ∑ k ∈ Icc 0 1, f k * (1 + t) ^ k =
      ∑ k ∈ Icc 1 1, (1 : ℂ) * t ^ k := by
    rw [h01, Icc_self, sum_singleton]
    simp [f, sum_insert]
  have h := sum_gammaBinom_of_binomial_poly_identity_q_even 0 1 1 1
    f (fun _ => 1) (fun k => k) (fun k => k) hP
    (fun j _ => ⟨j, by omega⟩) (fun j _ => ⟨j, by omega⟩) v hv
  rw [h01, show Icc ((1 + 1) / 2 : ℕ) (1 / 2) = ∅ by decide, sum_empty] at h
  simpa [shiftedTerm, f, sum_insert] using h
