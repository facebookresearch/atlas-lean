/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIdealAnnihilatorAction
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIdealAnnihilatorAction
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Orbits of the square-zero ideal action on a disk annihilator

The translation action is free. Its orbits are exactly the fibres of the map
that takes the native disk coordinate modulo the ideal. Thus the native orbit
quotient embeds into the stage-ring quotient. Its image consists precisely of
the residue classes represented by square-zero annihilators of the ideal.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] {T : C}
  (I : Ideal (T ⟶ R)) (hI : I * I = ⊥)

local notation "Fibre" => idealAnnihilatorFibre R I hI

local instance : AddAction I Fibre := idealAnnihilatorAddAction R I hI

private theorem action_coord (a : I) (x : Fibre) :
    (a +ᵥ x).val ≫ ι R = x.val ≫ ι R + (a : T ⟶ R) :=
  idealAnnihilatorTranslate_coord R I hI a x

/-- The actual ideal action on the common annihilator fibre is free. -/
theorem idealAnnihilator_isCancelVAdd : IsCancelVAdd I Fibre where
  left_cancel' a x y h := by
    apply Subtype.ext
    apply firstOrderInfinitesimals.hom_ext
    have hc := congrArg (fun z : Fibre ↦ z.val ≫ ι R) h
    rw [action_coord R I hI, action_coord R I hI] at hc
    exact add_right_cancel hc
  right_cancel' a b x h := by
    apply Subtype.ext
    have hc := congrArg (fun z : Fibre ↦ z.val ≫ ι R) h
    rw [action_coord R I hI, action_coord R I hI] at hc
    exact add_left_cancel hc

/-- Two points lie in the same native orbit exactly when their coordinates have the same
residue class in the stage ring modulo the ideal. -/
theorem idealAnnihilator_orbitRel_iff (x y : Fibre) :
    AddAction.orbitRel I Fibre x y ↔
      Ideal.Quotient.mk I (x.val ≫ ι R) = Ideal.Quotient.mk I (y.val ≫ ι R) := by
  change (∃ a : I, a +ᵥ y = x) ↔ _
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  constructor
  · rintro ⟨a, ha⟩
    have hc := congrArg (fun z : Fibre ↦ z.val ≫ ι R) ha
    rw [action_coord R I hI] at hc
    rw [← hc, add_comm, add_sub_cancel_right]
    exact a.property
  · intro h
    refine ⟨⟨x.val ≫ ι R - y.val ≫ ι R, h⟩, ?_⟩
    apply Subtype.ext
    apply firstOrderInfinitesimals.hom_ext
    rw [action_coord R I hI]
    change y.val ≫ ι R + (x.val ≫ ι R - y.val ≫ ι R) = x.val ≫ ι R
    rw [add_comm, sub_add_cancel]

/-- The actual orbit quotient embeds by sending an orbit to the residue class of its native
coordinate. This map need not reach all residues. -/
def idealAnnihilatorOrbitEmbedding : AddAction.orbitRel.Quotient I Fibre ↪ ((T ⟶ R) ⧸ I) where
  toFun := Quotient.lift (fun x : Fibre ↦ Ideal.Quotient.mk I (x.val ≫ ι R))
    (fun x y h ↦ (idealAnnihilator_orbitRel_iff R I hI x y).mp h)
  inj' := by
    intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro x y h
    apply Quotient.sound
    exact (idealAnnihilator_orbitRel_iff R I hI x y).mpr h

@[simp] theorem idealAnnihilatorOrbitEmbedding_mk (x : Fibre) :
    idealAnnihilatorOrbitEmbedding R I hI ⟦x⟧ = Ideal.Quotient.mk I (x.val ≫ ι R) := by
  unfold idealAnnihilatorOrbitEmbedding
  rfl

/-- A residue is in the image of the orbit embedding exactly when the given representative
squares to zero and annihilates the ideal. The conditions are independent of the representative. -/
theorem idealAnnihilatorOrbitEmbedding_mk_mem_range (r : T ⟶ R) :
    Ideal.Quotient.mk I r ∈ Set.range (idealAnnihilatorOrbitEmbedding R I hI) ↔
      r * r = 0 ∧ ∀ a : I, r * (a : T ⟶ R) = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [idealAnnihilatorOrbitEmbedding_mk] at hq
    have hd := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := I) r (x.val ≫ ι R)).mp hq.symm
    let a : I := ⟨r - x.val ≫ ι R, hd⟩
    let y := a +ᵥ x
    have hy : y.val ≫ ι R = r := by
      change (a +ᵥ x).val ≫ ι R = r
      rw [action_coord R I hI]
      change x.val ≫ ι R + (r - x.val ≫ ι R) = r
      rw [add_comm, sub_add_cancel]
    rw [← hy]
    exact ⟨comp_ι_mul_comp_ι R y.val, (idealAnnihilator_condition R I hI y.val).mp y.property⟩
  · rintro ⟨hr, hAnn⟩
    let x : Fibre := ⟨firstOrderInfinitesimals.lift r hr,
      (idealAnnihilator_condition R I hI _).mpr (by
        rw [firstOrderInfinitesimals.lift_ι]
        exact hAnn)⟩
    refine ⟨⟦x⟧, ?_⟩
    rw [idealAnnihilatorOrbitEmbedding_mk]
    exact congrArg (Ideal.Quotient.mk I) (firstOrderInfinitesimals.lift_ι r hr)

end CategoryTheory.firstOrderInfinitesimals
