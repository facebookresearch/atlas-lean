/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.ResiduallyFinite

import Mathlib.Logic.Equiv.Fintype

/-!
# Residual finiteness of free groups

A nonidentity word survives in a finite permutation group. Extend left multiplication by
each generator, wherever it stays among the suffix values of the word, to a permutation.

The proof is adapted from the formalization of Puder and Parzanchevski's
*Measure Preserving Words are Primitive* (arXiv:1202.3269),
`FormalizedPapers/GroupTheory/PuderParzanchevski2014/FixedPoints/FreeGroups.lean`.
-/

namespace FreeGroup

universe u

open Classical in
private noncomputable def suffixValues {X : Type*} : List (X × Bool) → Finset (FreeGroup X)
  | [] => {1}
  | x :: w => insert (FreeGroup.mk (x :: w)) (suffixValues w)

private theorem mk_mem_suffixValues {X : Type*} (w : List (X × Bool)) :
    FreeGroup.mk w ∈ suffixValues w := by
  cases w <;> simp [suffixValues, ← FreeGroup.one_eq_mk]

open Classical in
private theorem one_mem_suffixValues {X : Type*} (w : List (X × Bool)) :
    (1 : FreeGroup X) ∈ suffixValues w := by
  induction w with
  | nil => simp [suffixValues]
  | cons x w ih => exact Finset.mem_insert_of_mem ih

private theorem exists_perm_mul_of_mem {X : Type*} (S : Finset (FreeGroup X)) :
    ∃ σ : X → Equiv.Perm S,
      ∀ (x : X) (g : S) (hg : FreeGroup.of x * (g : FreeGroup X) ∈ S),
        σ x g = ⟨FreeGroup.of x * (g : FreeGroup X), hg⟩ := by
  have h (x : X) : ∃ σ : Equiv.Perm S,
      ∀ g : {g : S // FreeGroup.of x * (g : FreeGroup X) ∈ S},
        σ g.val = ⟨FreeGroup.of x * (g.val : FreeGroup X), g.property⟩ := by
    apply Equiv.Perm.exists_extending_pair
    · exact Subtype.val_injective
    · intro a b h
      apply Subtype.ext
      apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val h)
  choose σ hσ using h
  exact ⟨σ, fun x g hg => hσ x ⟨g, hg⟩⟩

open Classical in
private theorem coe_lift_mk_apply {X : Type*} (S : Finset (FreeGroup X))
    (h1 : (1 : FreeGroup X) ∈ S) (σ : X → Equiv.Perm S)
    (hσ : ∀ (x : X) (g : S) (hg : FreeGroup.of x * (g : FreeGroup X) ∈ S),
      σ x g = ⟨FreeGroup.of x * (g : FreeGroup X), hg⟩)
    (w : List (X × Bool)) (hw : suffixValues w ⊆ S) :
    ((FreeGroup.lift σ (FreeGroup.mk w) ⟨1, h1⟩ : S) : FreeGroup X) = FreeGroup.mk w := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons x w ih =>
    have ht : suffixValues w ⊆ S := fun g hg => hw (Finset.mem_insert_of_mem hg)
    have ih' := ih ht
    have hm := hw (mk_mem_suffixValues (x :: w))
    let a : S := FreeGroup.lift σ (FreeGroup.mk w) ⟨1, h1⟩
    have ha : (a : FreeGroup X) = FreeGroup.mk w := ih'
    rcases x with ⟨x, b⟩
    cases b with
    | true =>
      have hprod : FreeGroup.mk ((x, true) :: w) = FreeGroup.of x * FreeGroup.mk w := rfl
      have hh : FreeGroup.of x * (a : FreeGroup X) ∈ S := by rwa [ha, ← hprod]
      rw [hprod, _root_.map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]
      change ((σ x a : S) : FreeGroup X) = FreeGroup.of x * FreeGroup.mk w
      rw [hσ x a hh]
      simp only [ha]
    | false =>
      have hprod : FreeGroup.mk ((x, false) :: w) =
          (FreeGroup.of x)⁻¹ * FreeGroup.mk w := rfl
      let b : S := ⟨FreeGroup.mk ((x, false) :: w), hm⟩
      have hb : FreeGroup.of x * (b : FreeGroup X) = (a : FreeGroup X) := by
        rw [ha]
        change FreeGroup.of x * FreeGroup.mk ((x, false) :: w) = FreeGroup.mk w
        rw [hprod, mul_inv_cancel_left]
      have hh : FreeGroup.of x * (b : FreeGroup X) ∈ S := by
        rw [hb]
        exact a.property
      have he : σ x b = a := (hσ x b hh).trans (Subtype.ext hb)
      rw [hprod, _root_.map_mul, _root_.map_inv, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]
      change (((σ x)⁻¹ a : S) : FreeGroup X) = (FreeGroup.of x)⁻¹ * FreeGroup.mk w
      rw [Equiv.Perm.inv_def, (Equiv.symm_apply_eq _).2 he.symm]
      exact hprod

private theorem exists_finite_monoidHom_apply_ne_one {X : Type u} (g : FreeGroup X) (hg : g ≠ 1) :
    ∃ (K : Type u) (_ : Group K) (_ : Finite K) (f : FreeGroup X →* K), f g ≠ 1 := by
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  let S := suffixValues w
  obtain ⟨σ, hσ⟩ := exists_perm_mul_of_mem S
  refine ⟨Equiv.Perm S, inferInstance, inferInstance, FreeGroup.lift σ, ?_⟩
  intro hf
  change FreeGroup.lift σ (FreeGroup.mk w) = 1 at hf
  have he := coe_lift_mk_apply S (one_mem_suffixValues w) σ hσ w (fun _ h => h)
  rw [hf] at he
  exact hg he.symm

/-- A free group on any type of generators is residually finite. -/
public instance instResiduallyFinite (X : Type u) : Group.ResiduallyFinite (FreeGroup X) :=
  Group.residuallyFinite_of_forall_exists_finite_monoidHom
    exists_finite_monoidHom_apply_ne_one

end FreeGroup
