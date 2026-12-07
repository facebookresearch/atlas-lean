/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTuplePermutation
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Orbit coordinates for fixed higher infinitesimal tuples

At any stage, a tuple fixed by each induced coordinate permutation is exactly a tuple
pulled back from the orbit labels. A numbering of the orbit quotient makes the latter an
ordinary higher infinitesimal tuple. Selecting representatives of the orbit labels reads
it off; the word equations remain valid even when a word repeats a label.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

local notation "HasTuple[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] (k : ℕ) {n m : ℕ}
  [HasProduct (fun _ : Fin n ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)] [HasTuple[R,k,n]]
  {G : Type*} [Group G] [MulAction G (Fin n)] {T : C}

/-- Pointwise fixed tuples are characterized by constancy of the coordinate on each orbit. -/
theorem permutationFixed_iff_orbitConst (z : T ⟶ higherInfinitesimalsTuple R k n) :
    (∀ g : G, (permutationAction R k n T).smul (MulAction.toPerm g) z = z) ↔
      ∀ i j : Fin n, MulAction.orbitRel G (Fin n) i j →
        z ≫ coord R k n i = z ≫ coord R k n j := by
  constructor
  · intro hz i j hij
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hij)
    have h := congrArg (· ≫ coord R k n j) (hz g⁻¹)
    rw [permutationAction_coord] at h
    simpa only [show (MulAction.toPerm g⁻¹ : Equiv.Perm (Fin n))⁻¹ j = g • j by
      change (g⁻¹)⁻¹ • j = g • j
      rw [inv_inv]] using h
  · intro hz g
    apply hom_ext R k n
    intro i
    rw [permutationAction_coord]
    exact hz _ _ (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g⁻¹, rfl⟩))

variable [HasProduct (fun _ : Fin m ↦ R)]
  [HasProduct (fun _ : Fin (k + 1) → Fin m ↦ R)] [HasTuple[R,k,m]]

local notation "Orbit[" G "," n "]" => MulAction.orbitRel.Quotient G (Fin n)

/-- Selecting by the orbit projection identifies orbit-indexed tuples with the pointwise
fixed tuples for the actual permutations. The inverse selects any chosen representatives
of the numbered orbits, so its words are original words with those representatives. -/
def orbitFixedTupleEquiv (e : Orbit[G,n] ≃ Fin m) :
    (T ⟶ higherInfinitesimalsTuple R k m) ≃
      {z : T ⟶ higherInfinitesimalsTuple R k n //
        ∀ g : G, (permutationAction R k n T).smul (MulAction.toPerm g) z = z} where
  toFun z := ⟨z ≫ select R k (fun i ↦ e (Quotient.mk _ i)),
    (permutationFixed_iff_orbitConst R k _).2 (fun i j h ↦ by
      rw [Category.assoc, Category.assoc, select_coord, select_coord, Quotient.sound h])⟩
  invFun z := z.val ≫ select R k (fun j ↦ (e.symm j).out)
  left_inv z := by
    apply hom_ext R k m
    intro j
    simp only [Category.assoc, select_coord, Quotient.out_eq, Equiv.apply_symm_apply]
  right_inv z := by
    apply Subtype.ext
    apply hom_ext R k n
    intro i
    simp only [Category.assoc, select_coord, Equiv.symm_apply_apply]
    exact (permutationFixed_iff_orbitConst R k _).1 z.property _ _
      (Quotient.exact (Quotient.out_eq (Quotient.mk _ i)))

/-- The forward map literally selects the coordinate at the numbered orbit. -/
theorem orbitFixedTupleEquiv_apply_coord (e : Orbit[G,n] ≃ Fin m)
    (z : T ⟶ higherInfinitesimalsTuple R k m) (i : Fin n) :
    (orbitFixedTupleEquiv R k e z).val ≫ coord R k n i =
      z ≫ coord R k m (e (Quotient.mk _ i)) := by
  change (z ≫ select R k (fun j ↦ e (Quotient.mk _ j))) ≫ coord R k n i = _
  rw [Category.assoc, select_coord]

/-- The inverse reads an orbit coordinate at any original label in that orbit. -/
theorem orbitFixedTupleEquiv_symm_coord (e : Orbit[G,n] ≃ Fin m)
    (z : {z : T ⟶ higherInfinitesimalsTuple R k n //
      ∀ g : G, (permutationAction R k n T).smul (MulAction.toPerm g) z = z}) (i : Fin n) :
    (orbitFixedTupleEquiv R k e).symm z ≫ coord R k m (e (Quotient.mk _ i)) =
      z.val ≫ coord R k n i := by
  have h := orbitFixedTupleEquiv_apply_coord R k e ((orbitFixedTupleEquiv R k e).symm z) i
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end CategoryTheory.higherInfinitesimalsTuple
