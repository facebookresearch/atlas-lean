/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.KnuthBinomialTransformOdd

/-! # Odd-index transform endpoints -/

open Finset MetaMathlibExt

example (v : ℂ) (hv : -1 < v.re) :
    (1 / 4 : ℂ) * gammaBinom (4 + v) ((4 + v) / 2) * (gammaBinom (2 + v) (v / 2))⁻¹ =
      gammaBinom 0 0 * (gammaBinom (v / 2) (v / 2))⁻¹ +
        (1 / 4 : ℂ) * gammaBinom 2 1 * (gammaBinom ((2 + v) / 2) (v / 2))⁻¹ := by
  let g (k : ℕ) : ℂ := if k = 2 then 2 else 1
  have h13 : Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have h12 : Icc (1 : ℕ) 2 = {1, 2} := by decide
  have h := sum_gammaBinom_of_binomial_poly_identity_q_odd 0 0 1 3 (fun _ => 1) g
    (fun _ => 2) (fun k => k - 1)
    (by intro z; norm_num [h13, g, Finset.sum_insert]; ring)
    (by intro j hj; have hb := (mem_Icc.mp hj).1; exact ⟨j - 1, by omega⟩)
    (by intro j _; exact ⟨j, by omega⟩) v hv
  norm_num [h12, g, Finset.sum_insert] at h ⊢
  exact h

example (v : ℂ) (hv : -1 < v.re) :
    (-1 : ℂ) * gammaBinom v (v / 2) * (gammaBinom v (v / 2))⁻¹ +
      (1 / 2 : ℂ) * gammaBinom (2 + v) ((2 + v) / 2) * (gammaBinom (1 + v) (v / 2))⁻¹ = 0 := by
  let f (k : ℕ) : ℂ := if k = 0 then -1 else 1
  have h01 : Icc (0 : ℕ) 1 = {0, 1} := by decide
  have h21 : Icc (2 : ℕ) 1 = ∅ := by decide
  have h := sum_gammaBinom_of_binomial_poly_identity_q_odd 0 1 2 2 f (fun _ => 1)
    id (fun _ => 1)
    (by intro z; norm_num [h01, f, Finset.sum_insert])
    (by intro j _; exact ⟨0, rfl⟩)
    (by intro j hj; have hb := mem_Icc.mp hj; omega) v hv
  norm_num [h01, h21, f, Finset.sum_insert] at h ⊢
  exact h
