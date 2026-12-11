/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteTraceConjugacy
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! # Tests for determination by shifted power traces -/

open MathlibExt.LinearAlgebra.FiniteTraceDeterminationWanted

-- No trace at the zeroth or first power is supplied. The spaces can have different types.
example {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (A : Module.End ℚ V) (B : Module.End ℚ W)
    (hV : Module.finrank ℚ V ≤ 1) (hW : Module.finrank ℚ W ≤ 1)
    (hA : IsUnit A) (hB : IsUnit B) (sA : A.IsSemisimple) (sB : B.IsSemisimple)
    (h₈ : LinearMap.trace ℚ V (A ^ 8) = LinearMap.trace ℚ W (B ^ 8))
    (h₉ : LinearMap.trace ℚ V (A ^ 9) = LinearMap.trace ℚ W (B ^ 9)) :
    ∃ e : V ≃ₗ[ℚ] W, e.conj A = B := by
  apply (trace_powers_iff_linear_conjugate A B 1 7 hV hW hA hB sA sB).mp
  intro k hk hk'
  interval_cases k <;> assumption

-- On the rational line +1 and -1 agree at the eighth power but not at the ninth.
example : ¬ ∃ e : ℚ ≃ₗ[ℚ] ℚ, e.conj (1 : Module.End ℚ ℚ) = -1 := by
  have h₁ : (1 : Module.End ℚ ℚ).IsSemisimple := Module.End.isSemisimple_id
  intro h
  have ht := (trace_powers_iff_linear_conjugate (1 : Module.End ℚ ℚ) (-1) 1 7
    (by simp) (by simp) isUnit_one isUnit_one.neg h₁ (Module.End.isSemisimple_neg.mpr h₁)).mpr h
  have he := ht 2 (by decide) (by decide)
  norm_num [LinearMap.trace_one] at he

-- Without characteristic zero, identities in dimensions one and three over F₂ have equal
-- traces at *all* powers, even though their dimensions rule out conjugacy.
example :
    let K := ZMod 2
    let V := Fin 1 → K
    let W := Fin 3 → K
    (∀ j : ℕ, LinearMap.trace K V ((1 : Module.End K V) ^ j) =
      LinearMap.trace K W ((1 : Module.End K W) ^ j)) ∧
    ¬ ∃ e : V ≃ₗ[K] W, e.conj (1 : Module.End K V) = 1 := by
  intro K V W
  constructor
  · intro j
    simp only [one_pow, LinearMap.trace_one, V, W, Module.finrank_pi, Fintype.card_fin]
    decide
  · rintro ⟨e, _⟩
    have h := e.finrank_eq
    simp [V, W] at h

-- Even over ℚ, finrank ≤ r cannot replace finite dimensionality: with r = 0 the trace
-- window is empty for both these spaces, yet they are not isomorphic.
example :
    Module.finrank ℚ (Polynomial ℚ) = 0 ∧ Module.finrank ℚ (Fin 0 → ℚ) = 0 ∧
      IsEmpty (Polynomial ℚ ≃ₗ[ℚ] (Fin 0 → ℚ)) := by
  refine ⟨Module.finrank_of_not_finite (Polynomial.not_finite (R := ℚ)), by simp, ⟨?_⟩⟩
  intro e
  exact zero_ne_one (e.injective (Subsingleton.elim (e 0) (e 1)))
