/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HigmanInfiniteSimple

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

-- Trees: leaves, splitting, vines, complete trees and joins.
example : (PrefixTree.vine 2).leaves = [[false], [true, false], [true, true]] := rfl
example : ((PrefixTree.vine 1).split 0).leaves = [[false, false], [false, true], [true]] := rfl
example : (PrefixTree.full 2).size = 4 := rfl
example : PrefixTree.join (PrefixTree.vine 1) ((PrefixTree.vine 1).split 0) =
    (PrefixTree.vine 1).split 0 := rfl

-- Splitting a position of a code of three words.
example : Gens.ins (k := 3) 1 1 false = 1 ∧ Gens.ins (k := 3) 1 1 true = 2 ∧
    Gens.ins (k := 3) 1 2 false = 3 := by decide

-- Membership in the model, and the identification with the presented group.
example : x0 ∈ V := x0_mem
example : swapCones [false] [true, true] ∈ V := swapCones_mem _ _
example (w : Pres) : (presEquivV w : Equiv.Perm Cantor) = toModel w := rfl
example : (presEquivV (PresentedGroup.of 2) : Equiv.Perm Cantor) = t0 := toModel_of 2

-- The model is simple and infinite, and so is the presented group.
example : IsSimpleGroup V := isSimpleGroup_V
example : Infinite V := inferInstance
example : Infinite Pres := Infinite.of_injective _ presEquivV.symm.injective

-- `Phi0` is trivial on right vines, and `S` sends an adjacent transposition to a generator.
example {G : Type*} [Group G] (g : Gens G) : Phi0 g (PrefixTree.vine 3) = 1 := Phi0_vine g 3
example {G : Type*} [Group G] (g : Gens G) (hg : g.Families) :
    g.S hg 4 (Equiv.swap 0 1) = g.t 0 := by
  simpa using g.S_swap hg 4 0 (by omega)

end ThompsonVTest
