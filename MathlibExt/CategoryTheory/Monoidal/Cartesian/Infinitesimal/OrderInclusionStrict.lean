/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.OrderInclusion
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.RingRepresentable
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Strict adjacent infinitesimal orders in `Type`

For every `r`, the residue of `2` in `ZMod (2^(r+2))` satisfies the defining equation
of `D_(r+1)` but not that of `D_r`. Consequently the native adjacent order inclusion
is not surjective in this model. This is a family of models, not an assertion about
an arbitrary ring object or about all adjacent orders in any one fixed ring.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped RingObj

namespace CategoryTheory.higherInfinitesimals

private def functionRings (A : Type) [Ring A] : (Type)ᵒᵖ ⥤ RingCat where
  obj S := RingCat.of (S.unop → A)
  map q := RingCat.ofHom (RingHom.pi fun s ↦ Pi.evalRingHom (fun _ ↦ A) (q.unop s))
  map_id _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
  map_comp _ _ := RingCat.hom_ext (RingHom.ext fun _ ↦ rfl)

private def functionRepresentation (A : Type) [Ring A] :
    (functionRings A ⋙ forget RingCat).RepresentableBy A where
  homEquiv {T} := by
    change (T ⟶ A) ≃ (T → A)
    exact
      { toFun := fun x t ↦ x t
        invFun := fun x ↦ ↾x
        left_inv := fun _ ↦ ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl)
        right_inv := fun _ ↦ rfl }
  homEquiv_comp _ _ := rfl

/-- The ring object on `ZMod (2^(r+2))` whose generalized elements have pointwise ring
operations, obtained by representing its presheaf of functions. -/
@[implicit_reducible]
def adjacentOrderRing (r : ℕ) : RingObj (C := Type) (ZMod (2 ^ (r + 2))) :=
  RingObj.ofRepresentableBy _ (functionRings _) (functionRepresentation _)

private def evalUnit (r : ℕ) :
    letI := adjacentOrderRing r
    (𝟙_ Type ⟶ ZMod (2 ^ (r + 2))) →+* ZMod (2 ^ (r + 2)) := by
  letI := adjacentOrderRing r
  exact (Pi.evalRingHom (fun _ : 𝟙_ Type ↦ ZMod (2 ^ (r + 2))) PUnit.unit).comp
    (RingObj.homRingEquiv _ (functionRings _) (functionRepresentation _) _).toRingHom

private theorem evalUnit_apply (r : ℕ) (x : 𝟙_ Type ⟶ ZMod (2 ^ (r + 2))) :
    evalUnit r x = x PUnit.unit := rfl

private theorem evalUnit_injective (r : ℕ) : Function.Injective (evalUnit r) := by
  intro x y h
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  exact h

private theorem two_pow_next_zero (r : ℕ) : (2 : ZMod (2 ^ (r + 2))) ^ (r + 2) = 0 := by
  have hc : ((2 ^ (r + 2) : ℕ) : ZMod (2 ^ (r + 2))) = 2 ^ (r + 2) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact hc.symm.trans (ZMod.natCast_self _)

private theorem two_pow_prev_ne_zero (r : ℕ) : (2 : ZMod (2 ^ (r + 2))) ^ (r + 1) ≠ 0 := by
  intro hz
  have hc : ((2 ^ (r + 1) : ℕ) : ZMod (2 ^ (r + 2))) = 2 ^ (r + 1) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp (hc.trans hz)
  exact Nat.not_dvd_of_pos_of_lt (pow_pos (by decide) _)
    (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self (r + 1))) hd

/-- In the indicated `Type` model, the actual inclusion `D_r ⟶ D_(r+1)` misses the
point with coordinate `2`, for every `r`, including `r = 0`. -/
theorem adjacentOrderInclusion_not_surjective (r : ℕ) :
    letI := adjacentOrderRing r
    ¬ Function.Surjective (orderInclusion (ZMod (2 ^ (r + 2))) (Nat.le_succ r)) := by
  let := adjacentOrderRing r
  let A := ZMod (2 ^ (r + 2))
  let a : 𝟙_ Type ⟶ A := ↾fun _ ↦ 2
  have ha : a ^ (r + 2) = 0 := by
    apply evalUnit_injective r
    rw [map_pow, map_zero]
    exact two_pow_next_zero r
  let b := lift A (r + 1) a ha
  intro h
  obtain ⟨x, hx⟩ := h (b PUnit.unit)
  let p : 𝟙_ Type ⟶ higherInfinitesimals A r := ↾fun _ ↦ x
  have ht : p ≫ orderInclusion A (Nat.le_succ r) = b :=
    ConcreteCategory.hom_ext _ _ (fun u ↦ by cases u; exact hx)
  have hc : p ≫ ι A r = a := by
    simpa only [Category.assoc, orderInclusion_ι, b, lift_ι] using
      congrArg (fun x : 𝟙_ Type ⟶ higherInfinitesimals A (r + 1) ↦ x ≫ ι A (r + 1)) ht
  have hz := comp_ι_pow A r p
  rw [hc] at hz
  have he := congrArg (evalUnit r) hz
  rw [map_pow, map_zero] at he
  exact two_pow_prev_ne_zero r he

/-- The adjacent order inclusion is not an epimorphism of types in this family of models. -/
theorem adjacentOrderInclusion_not_epi (r : ℕ) :
    letI := adjacentOrderRing r
    ¬ Epi (orderInclusion (ZMod (2 ^ (r + 2))) (Nat.le_succ r)) := by
  let := adjacentOrderRing r
  exact fun h ↦ adjacentOrderInclusion_not_surjective r ((epi_iff_surjective _).1 h)

end CategoryTheory.higherInfinitesimals
