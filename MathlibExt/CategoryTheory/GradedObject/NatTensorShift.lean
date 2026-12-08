/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.UniverseTensorExactness
public import MathlibExt.CategoryTheory.GradedObject.Preadditive
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonnegative tensor shift with zero degree zero

When the first graded module vanishes in degree zero, shifting its
degrees down by one shifts the native tensor product down by one.
The maps use the canonical tensor summand inclusions and retain every
actual coefficient object.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace CategoryTheory.GradedObject

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)

variable (A B : GradedObject ℕ MC)

/-- The native tensor summands shift their first index up by one. -/
def tensorNatSucc (n : ℕ) : ((fun p => A (p + 1)) ⊗ B) n ⟶ (A ⊗ B) (n + 1) :=
  Monoidal.tensorObjDesc (fun p q h => Monoidal.ιTensorObj A B (p + 1) q (n + 1) (by omega))

/-- Lower the positive first index; the zero-index summand has the zero map. -/
def tensorNatSuccInv (n : ℕ) : (A ⊗ B) (n + 1) ⟶ ((fun p => A (p + 1)) ⊗ B) n :=
  Monoidal.tensorObjDesc (fun p q h => by
    cases p with
    | zero => exact 0
    | succ p => exact Monoidal.ιTensorObj (fun p => A (p + 1)) B p q n (by omega))

/-- The native tensor shift is an isomorphism once the omitted first object is zero. -/
def tensorNatSuccIso (hA : IsZero (A 0)) (n : ℕ) :
    ((fun p => A (p + 1)) ⊗ B) n ≅ (A ⊗ B) (n + 1) where
  hom := tensorNatSucc A B n
  inv := tensorNatSuccInv A B n
  hom_inv_id := by
    apply Monoidal.tensorObj_ext
    intro p q h
    simp only [tensorNatSucc, tensorNatSuccInv, Category.assoc,
      Monoidal.ι_tensorObjDesc_assoc, Monoidal.ι_tensorObjDesc, Category.comp_id]
  inv_hom_id := by
    apply Monoidal.tensorObj_ext
    intro p q h
    cases p with
    | zero => exact ((tensorRight (B q)).map_isZero hA).eq_of_src _ _
    | succ p =>
        simp only [tensorNatSucc, tensorNatSuccInv, Category.assoc,
          Monoidal.ι_tensorObjDesc_assoc, Monoidal.ι_tensorObjDesc, Category.comp_id]

end CategoryTheory.GradedObject
