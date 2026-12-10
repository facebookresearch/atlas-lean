/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeometryOfNumbers.PolynomialDegreeBox

import Mathlib.Tactic.FinCases

open Polynomial

-- A one-row system at equality: a nonzero multiple of X of degree at most one.
example {K : Type} [Field K] : ∃ f : K[X], f ≠ 0 ∧ X ∣ f ∧ f.degree ≤ 1 := by
  obtain ⟨v,hv,hd,hb,_⟩ := exists_vector_congruence_degree_box (m := 1) (n := 1)
    (fun _ _ ↦ (1 : K[X])) (fun _ ↦ X) (fun _ ↦ X_ne_zero) (fun _ ↦ 1) 0 (by simp)
  refine ⟨v 0, ?_, by simpa using hd 0, by simpa using hb⟩
  intro h; apply hv; funext i; fin_cases i; exact h
