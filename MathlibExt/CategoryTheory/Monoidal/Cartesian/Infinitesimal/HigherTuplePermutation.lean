/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleSelection
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Coordinate permutations of higher infinitesimal tuples

Coordinate permutations act on generalized points by selecting with the inverse
permutation. A nonzero scalar infinitesimal at the same stage distinguishes any
two permutations by placing that scalar on a single coordinate axis.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k n : ℕ)

private theorem axisWords {T : C} (a : T ⟶ R) (ha : a ^ (k + 1) = 0) (j : Fin n)
    (w : Fin (k + 1) → Fin n) : (∏ l, if w l = j then a else 0) = 0 := by
  by_cases hw : ∀ l, w l = j
  · simp only [hw, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ha]
  · obtain ⟨l, hl⟩ := not_forall.mp hw
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right hl)

variable
  [HasProduct (fun _ : Fin n ↦ R)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)]
  [HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ C ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))]

/-- A permutation `σ` acts on a generalized tuple by selecting coordinate `σ⁻¹ i`
at output label `i`. The inverse makes this a left action. -/
@[instance_reducible]
def permutationAction (T : C) :
    MulAction (Equiv.Perm (Fin n)) (T ⟶ higherInfinitesimalsTuple R k n) where
  smul σ z := z ≫ select R k (⇑σ⁻¹)
  one_smul z := by
    change z ≫ select R k (id : Fin n → Fin n) = z
    rw [select_id, Category.comp_id]
  mul_smul σ τ z := by
    change z ≫ select R k (⇑(σ * τ)⁻¹) = (z ≫ select R k (⇑τ⁻¹)) ≫ select R k (⇑σ⁻¹)
    rw [mul_inv_rev, Category.assoc, select_comp]
    rfl

/-- Reading a coordinate of the permuted point reads the original coordinate at the
inverse-permuted label. -/
theorem permutationAction_coord {T : C} (σ : Equiv.Perm (Fin n))
    (z : T ⟶ higherInfinitesimalsTuple R k n) (i : Fin n) :
    (permutationAction R k n T).smul σ z ≫ coord R k n i = z ≫ coord R k n (σ⁻¹ i) := by
  change (z ≫ select R k (⇑σ⁻¹)) ≫ coord R k n i = _
  rw [Category.assoc, select_coord]

/-- A generalized scalar infinitesimal with nonzero coordinate makes the native
permutation action faithful at that stage. -/
theorem permutationAction_faithful {T : C}
    [HasEqualizer ((𝟙 R : R ⟶ R) ^ (k + 1)) (0 : R ⟶ R)]
    (x : T ⟶ higherInfinitesimals R k) (hx : x ≫ higherInfinitesimals.ι R k ≠ 0) :
    @FaithfulSMul (Equiv.Perm (Fin n)) (T ⟶ higherInfinitesimalsTuple R k n)
      (permutationAction R k n T).toSMul := by
  refine @FaithfulSMul.mk (Equiv.Perm (Fin n)) (T ⟶ higherInfinitesimalsTuple R k n)
    (permutationAction R k n T).toSMul ?_
  intro σ τ h
  apply inv_injective
  apply Equiv.ext
  intro i
  let a := x ≫ higherInfinitesimals.ι R k
  let j := σ⁻¹ i
  have ha : a ^ (k + 1) = 0 := higherInfinitesimals.comp_ι_pow R k x
  let axis := lift R k n (fun l ↦ if l = j then a else 0) (axisWords R k n a ha j)
  have he := congrArg (fun z : T ⟶ higherInfinitesimalsTuple R k n ↦ z ≫ coord R k n i) (h axis)
  change (permutationAction R k n T).smul σ axis ≫ coord R k n i =
    (permutationAction R k n T).smul τ axis ≫ coord R k n i at he
  rw [permutationAction_coord, permutationAction_coord] at he
  change (lift R k n _ (axisWords R k n a ha j)) ≫ coord R k n (σ⁻¹ i) =
    (lift R k n _ (axisWords R k n a ha j)) ≫ coord R k n (τ⁻¹ i) at he
  rw [lift_coord, lift_coord, ite_eq_left (show σ⁻¹ i = j from rfl)] at he
  by_contra hne
  rw [ite_eq_right (show τ⁻¹ i ≠ j from Ne.symm hne)] at he
  exact hx he

/-- If all coordinates vanish at a given stage and two labels differ, the native
permutation action at that stage is not faithful. -/
theorem permutationAction_not_faithful {T : C} {i j : Fin n} (hij : i ≠ j)
    (hz : ∀ (z : T ⟶ higherInfinitesimalsTuple R k n) (l : Fin n), z ≫ coord R k n l = 0) :
    ¬ @FaithfulSMul (Equiv.Perm (Fin n)) (T ⟶ higherInfinitesimalsTuple R k n)
      (permutationAction R k n T).toSMul := by
  intro hf
  have he : Equiv.swap i j = (1 : Equiv.Perm (Fin n)) := hf.eq_of_smul_eq_smul fun z ↦ by
    apply hom_ext R k n
    intro l
    exact ((permutationAction_coord R k n _ z l).trans (hz z _)).trans
      ((permutationAction_coord R k n _ z l).trans (hz z _)).symm
  have hv := congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ i) he
  rw [Equiv.swap_apply_left] at hv
  exact hij hv.symm

end CategoryTheory.higherInfinitesimalsTuple
