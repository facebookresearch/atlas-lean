/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.GreensRelations
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Pi

/-!
# Tests for the group of an idempotent

A rank-two projection in the finite transformation semigroup on three points
has a nontrivial `𝓗`-class. The supplied group has the projection as identity,
and the transformation swapping its image has order two and is its own inverse.
The ambient identity lies outside this class.

Source: J.-É. Pin, "Syntactic semigroups", in G. Rozenberg and A. Salomaa
(eds.), _Handbook of Formal Languages_, vol. 1, Springer, 1997, pp. 679–746,
§2.8 (Green's relations).
-/

namespace MathlibExtTest.TheoryOfComputation.GreensRelations

open Cslib.GreensRelationsWanted

private abbrev Transformation := Function.End (Fin 3)

private instance : Fintype Transformation := inferInstanceAs (Fintype (Fin 3 → Fin 3))

private instance : DecidableEq Transformation :=
  inferInstanceAs (DecidableEq (Fin 3 → Fin 3))

private def projection : Transformation := fun i => if i = 1 then 1 else 0

private def swap : Transformation := fun i => if i = 1 then 0 else 1

private theorem projection_idempotent : IsIdempotentElem projection := by
  change projection * projection = projection
  decide

private theorem swap_squared : swap * swap = projection := by decide

private theorem swap_ne_projection : swap ≠ projection := by decide

private theorem swap_mem : swap ∈ greensHClass Transformation projection := by
  refine ⟨⟨swap, swap, ?_, ?_⟩, ⟨swap, swap, ?_, ?_⟩⟩ <;>
    simp only [← WithOne.coe_mul, WithOne.coe_inj] <;> decide

example : projection ≠ (1 : Transformation) := by decide

example : ¬ greensH Transformation (1 : Transformation) projection := by
  intro h
  rcases h.1 with ⟨x, _, hx, _⟩
  cases x using WithOne.recOneCoe with
  | one =>
    have h : (1 : Transformation) = projection := by
      simpa only [mul_one, WithOne.coe_inj] using hx
    exact (by decide : projection ≠ (1 : Transformation)) h.symm
  | coe f =>
    have h : (1 : Transformation) = projection * f := by
      simpa only [← WithOne.coe_mul, WithOne.coe_inj] using hx
    have htwo := congrFun h (2 : Fin 3)
    change (2 : Fin 3) = (if f 2 = 1 then 1 else 0) at htwo
    split at htwo
    · exact (by decide : (2 : Fin 3) ≠ 1) htwo
    · exact (by decide : (2 : Fin 3) ≠ 0) htwo

example : ∃ (_ : Group ↥(greensHClass Transformation projection))
    (s : ↥(greensHClass Transformation projection)),
    (1 : ↥(greensHClass Transformation projection)).1 = projection ∧
    s.1 = swap ∧ s ≠ 1 ∧ s * s = 1 ∧ s⁻¹ = s := by
  obtain ⟨g, hmem, hidentity, hmul⟩ :=
    greens_h_class_idempotent_is_group Transformation projection projection_idempotent
  let : Group ↥(greensHClass Transformation projection) := g
  let s : ↥(greensHClass Transformation projection) := ⟨swap, swap_mem⟩
  have hone : (1 : ↥(greensHClass Transformation projection)).1 = projection :=
    congrArg Subtype.val hidentity
  have hsquare : s * s = 1 := by
    apply Subtype.ext
    rw [hmul]
    exact swap_squared.trans hone.symm
  refine ⟨g, s, hone, rfl, ?_, hsquare, ?_⟩
  · intro h
    exact swap_ne_projection ((congrArg Subtype.val h).trans hone)
  · exact inv_eq_of_mul_eq_one_left hsquare

end MathlibExtTest.TheoryOfComputation.GreensRelations
