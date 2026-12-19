/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BooleanFaceCoefficientExtrema
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f c : Finset (Fin 3) → ℤ) (bits : ∀ R, f R=0 ∨ f R=1)
    (rep : ∀ R, f R=∑ T∈R.powerset,c T) : c univ ≤ 4 := by
  have h := (boolean_face_coefficient_extrema f c bits rep univ univ_nonempty).2.1
  norm_num at h ⊢; exact h

/-- On the proper face `{0}` of `Fin 2`, both endpoints `±1` are pinned to their checkerboards. -/
example (f c : Finset (Fin 2) → ℤ) (bits : ∀ R, f R=0 ∨ f R=1)
    (rep : ∀ R, f R=∑ T∈R.powerset,c T) :
    (c {0} = 1 ↔ f ∅ = 0 ∧ f {0} = 1) ∧ (c {0} = -1 ↔ f ∅ = 1 ∧ f {0} = 0) := by
  have h := boolean_face_coefficient_extrema f c bits rep {0} (singleton_nonempty 0)
  rw [show ({0} : Finset (Fin 2)).powerset = {∅, {0}} by decide] at h
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, card_empty,
    card_singleton] at h
  norm_num at h
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- A table that is not a checkerboard on the face `{0}` (equal values at `∅` and `{0}`, as for
the monomial `x₀x₁`) has its coefficient at `{0}` strictly between the endpoints. -/
example (f c : Finset (Fin 2) → ℤ) (bits : ∀ R, f R=0 ∨ f R=1)
    (rep : ∀ R, f R=∑ T∈R.powerset,c T) (flat : f ∅ = f {0}) : -1 < c {0} ∧ c {0} < 1 := by
  have h := boolean_face_coefficient_extrema f c bits rep {0} (singleton_nonempty 0)
  rw [show ({0} : Finset (Fin 2)).powerset = {∅, {0}} by decide] at h
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, card_empty,
    card_singleton] at h
  norm_num at h
  omega
