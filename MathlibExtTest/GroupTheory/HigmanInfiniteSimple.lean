/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HigmanInfiniteSimple.Faithful

/-! # Tests for the finite presentation of Thompson's group `V` -/

namespace ThompsonVTest

open ThompsonV Cantor

-- `x₀` maps `00q ↦ 0q`, `01q ↦ 10q` and `1q ↦ 11q`.
example (q : Cantor) : x0 (cons false (cons false q)) = cons false q := rfl
example (q : Cantor) : x0 (cons false (cons true q)) = cons true (cons false q) := rfl
example (q : Cantor) : x0 (cons true q) = cons true (cons true q) := rfl

-- `t₀` exchanges the cones `0` and `10` and fixes the cone `11`.
example (q : Cantor) : t0 (cons false q) = cons true (cons false q) := t0_f q
example (q : Cantor) : t0 (cons true (cons true q)) = cons true (cons true q) := t0_tt q

-- `x₁` acts as `x₀` inside the cone `1` and fixes the cone `0`.
example (q : Cantor) : iota [true] x0 (cons true (cons false (cons false q))) =
    cons true (cons false q) := rfl
example (q : Cantor) : iota [true] x0 (cons false q) = cons false q := iota_t_f x0 q

-- The presentation is finite and its generators go to the model generators.
example : relators.Finite := relators_finite
example : toModel (PresentedGroup.of 0) = x0 := toModel_of 0
example : toModel (PresentedGroup.of 4) = u0 := toModel_of 4

-- Thompson's group `F` relation `x₀ x₂ x₀⁻¹ = x₃` holds in the presented group.
example : presGens.x 0 * presGens.x 2 * (presGens.x 0)⁻¹ = presGens.x 3 :=
  presGens_families.F 0 2 (by omega)

-- The generators `x₀` and `t₀` of the presented group do not commute.
example : (PresentedGroup.of 0 : Pres) * PresentedGroup.of 2 ≠
    PresentedGroup.of 2 * PresentedGroup.of 0 := by
  intro h
  have h' := congrArg (fun w => toModel w (cons false (cons false (fun _ => false)))) h
  simp only [map_mul, toModel_of, Equiv.Perm.mul_apply] at h'
  change x0 (t0 _) = t0 (x0 _) at h'
  simp [cons_inj] at h'

end ThompsonVTest
