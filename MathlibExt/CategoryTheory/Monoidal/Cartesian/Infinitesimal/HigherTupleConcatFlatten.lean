/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleConcatIndexed

/-!
# Flattening indexed concatenations of higher tuples

The native comparison from iterated products to a product over a dependent sum commutes
with concatenation. The enumerations identify each final label with its original inner
block and coordinate.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe v u w w'

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

local notation "HasWords[" R "," k "," n "]" =>
  HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R)

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R]

private theorem eqToHom_order_coord {k l N : ℕ} [HasProduct (fun _ : Fin N ↦ R)]
    [HasWords[R,k,N]] [HasTupleEqualizer[R,k,N]]
    [HasWords[R,l,N]] [HasTupleEqualizer[R,l,N]] (h : k = l) (i : Fin N) :
    (eqToHom (by subst l; rfl) : higherInfinitesimalsTuple R k N ⟶
      higherInfinitesimalsTuple R l N) ≫ coord R l N i = coord R k N i := by
  subst l
  exact Category.id_comp _

local notation "Parts[" R "," k "," n "]" =>
  (fun b a ↦ higherInfinitesimalsTuple R (k b a) (n b a))

variable {B : Type w} [Fintype B] {I : B → Type w'} [∀ b, Fintype (I b)]
  (k n : ∀ b, I b → ℕ) (m : B → ℕ) {N : ℕ}
  [∀ b a, HasProduct (fun _ : Fin (n b a) ↦ R)]
  [∀ b a, HasWords[R,k b a,n b a]] [∀ b a, HasTupleEqualizer[R,k b a,n b a]]
  [∀ b, HasProduct (Parts[R,k,n] b)] [HasProduct (fun b ↦ ∏ᶜ Parts[R,k,n] b)]

local notation "GroupOrders[" k "]" => (fun b ↦ ∑ a, k b a)
local notation "Flat[" f "]" => (fun p ↦ f (Sigma.fst p) (Sigma.snd p))

variable [∀ b, HasProduct (fun _ : Fin (m b) ↦ R)]
  [∀ b, HasWords[R,(GroupOrders[k] b),m b]] [∀ b, HasTupleEqualizer[R,(GroupOrders[k] b),m b]]
  [HasProduct (fun b ↦ higherInfinitesimalsTuple R (GroupOrders[k] b) (m b))]
  [HasProduct (fun _ : Fin N ↦ R)]
  [HasWords[R,(∑ b, GroupOrders[k] b),N]] [HasTupleEqualizer[R,(∑ b, GroupOrders[k] b),N]]
  [HasWords[R,(∑ p : Σ b, I b, Flat[k] p),N]]
  [HasTupleEqualizer[R,(∑ p : Σ b, I b, Flat[k] p),N]]

/-- Concatenating the inner groups and then the outer group agrees with concatenating over
all blocks at once after the native product comparison. A flat label `⟨⟨b,a⟩,j⟩` goes to
`outer ⟨b, inner b ⟨a,j⟩⟩` on either path. The order transport is the finite sum over a
sigma type. -/
theorem concatIndexed_flatten
    (inner : ∀ b, (Σ a : I b, Fin (n b a)) ≃ Fin (m b))
    (outer : (Σ b, Fin (m b)) ≃ Fin N) :
    Limits.Pi.map (fun b ↦ concatIndexed R (k b) (n b) (inner b)) ≫
        concatIndexed R GroupOrders[k] m outer ≫
        eqToHom (by congr 1; exact (Fintype.sum_sigma (Flat[k])).symm) =
      (piPiIso I Parts[R,k,n]).hom ≫
        concatIndexed R (Flat[k]) (Flat[n])
          ((Equiv.sigmaAssoc (fun b a ↦ Fin (n b a))).trans
            ((Equiv.sigmaCongrRight inner).trans outer)) := by
  apply hom_ext R (∑ p : Σ b, I b, Flat[k] p) N
  intro i
  obtain ⟨⟨b, l⟩, rfl⟩ := outer.surjective i
  obtain ⟨⟨a, j⟩, rfl⟩ := (inner b).surjective l
  simp only [Category.assoc,
    eqToHom_order_coord R (Fintype.sum_sigma (Flat[k])).symm,
    concatIndexed_coord, Pi.map_π_assoc]
  let e := (Equiv.sigmaAssoc (fun b a ↦ Fin (n b a))).trans
    ((Equiv.sigmaCongrRight inner).trans outer)
  change _ = (piPiIso I Parts[R,k,n]).hom ≫
    concatIndexed R (Flat[k]) (Flat[n]) e ≫ coord R _ N (e ⟨⟨b, a⟩, j⟩)
  rw [concatIndexed_coord, piPiIso, Pi.lift_comp_π_assoc]
  exact (Category.assoc _ _ _).symm

end CategoryTheory.higherInfinitesimalsTuple
