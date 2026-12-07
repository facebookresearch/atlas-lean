/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectionFiber
import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackSelectionFiber

/-!
# Stage restriction of wide higher-tuple selection fibers

Both directions of the selection fiber equivalence commute with precomposition.
The prescribed target moves along the same stage map; in particular, the omitted
choices are then over the moved target's base, even for the empty selector.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w w'

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type w'} {T U : C} {B : CommRingObjCat C} {A : I → CommRingObjCat C}
  (f : ∀ i, A i ⟶ B) (choose : J → I) (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (A i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (A i).X)]
  [∀ i, HasTupleEqualizer[(A i).X,k,n]]
  (t : WidePullbackCone (fun j ↦ map k n (f (choose j))))
  (y : T ⟶ t.pt) (g : U ⟶ T)

local notation "Data[" a "]" => WideTupleSelectionFiberData f choose k n t a

/-- Precompose each omitted tuple by the stage map, transporting the repeated
selection equations and using the base of the new prescribed target. -/
@[expose]
def WideTupleSelectionFiberData.precomp (z : Data[y]) : Data[g ≫ y] where
  omitted i := ⟨g ≫ (z.omitted i).val, by
    rw [Category.assoc, (z.omitted i).property, Category.assoc]⟩
  repeated j j' h := by
    let X (i : I) := higherInfinitesimalsTuple (A i).X k n
    have transport {i i' : I} (e : i = i') (p : T ⟶ X i) :
        cast (congrArg (fun i ↦ U ⟶ X i) e) (g ≫ p) =
          g ≫ cast (congrArg (fun i ↦ T ⟶ X i) e) p := by
      cases e
      rfl
    rw [Category.assoc, Category.assoc, transport h, z.repeated j j' h]

variable (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s) (ht : IsLimit t)

local notation "selected" => widePullbackTupleFactorMap f choose k n s t ht
local notation "Fiber[" a "]" => { z // z ≫ selected = a }
local notation "comparison[" a "]" => wideTupleSelectionFiberEquiv f choose k n t a s hs ht

/-- Precomposition restricts a point of the actual fiber to a point over the moved target. -/
@[expose]
def wideTupleSelectionFiberPrecomp (z : Fiber[y]) : Fiber[g ≫ y] :=
  ⟨g ≫ z.val, by rw [Category.assoc, z.property]⟩

/-- Reading the omitted coordinates of the restricted native point is the same as
restricting the omitted coordinates of the original point. -/
theorem wideTupleSelectionFiberEquiv_precomp (z : Fiber[y]) :
    comparison[g ≫ y] (wideTupleSelectionFiberPrecomp f choose k n t y g s ht z) =
      (comparison[y] z).precomp f choose k n t y g := by
  apply WideTupleSelectionFiberData.ext
  funext i
  apply Subtype.ext
  change (g ≫ z.val) ≫ s.π i.val = g ≫ z.val ≫ s.π i.val
  exact Category.assoc _ _ _

/-- The inverse native lift commutes with the same restriction of the prescribed target. -/
theorem wideTupleSelectionFiberEquiv_symm_precomp (z : Data[y]) :
    comparison[g ≫ y].symm (z.precomp f choose k n t y g) =
      wideTupleSelectionFiberPrecomp f choose k n t y g s ht (comparison[y].symm z) := by
  apply (comparison[g ≫ y]).injective
  rw [Equiv.apply_symm_apply, wideTupleSelectionFiberEquiv_precomp, Equiv.apply_symm_apply]

end CategoryTheory.higherInfinitesimalsTuple
