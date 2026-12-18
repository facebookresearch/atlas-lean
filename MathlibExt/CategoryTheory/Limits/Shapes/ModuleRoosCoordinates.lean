/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import MathlibExt.Algebra.Homology.LimOne
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The original module Roos difference in concrete product coordinates

The native module product Iso identifies the chosen categorical product with
the product of its carriers. Its projections identify the original categorical
difference with the existing element difference map. The existing recursive
surjectivity theorem therefore proves epimorphy without a linear section.
Ring and module carrier universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R] (A : ℕᵒᵖ ⥤ ModuleCat.{v} R)

local notation "E" => ModuleCat.piIsoPi (fun m : ℕ => A.obj (op m))

/-- The native product chart reads each original chosen-product projection. -/
theorem moduleRoos_product_coordinate
    (a : (sequentialProduct A : ModuleCat.{v} R).carrier) (m : ℕ) :
    ((E).hom.hom a) m = (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a := by
  have h := congrArg
    (fun f : sequentialProduct A ⟶ A.obj (op m) => f.hom a)
    (ModuleCat.piIsoPi_hom_ker_subtype (fun m : ℕ => A.obj (op m)) m)
  change ((E).hom.hom a) m = (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a at h
  exact h

/-- The inverse product chart assembles the actual prescribed carrier coordinates. -/
theorem moduleRoos_product_inverse_coordinate (a : ∀ m : ℕ, A.obj (op m)) (m : ℕ) :
    (Pi.π (fun m : ℕ => A.obj (op m)) m).hom ((E).inv.hom a) = a m := by
  have h := congrArg
    (fun f : ModuleCat.of R (∀ m : ℕ, A.obj (op m)) ⟶ A.obj (op m) => f.hom a)
    (ModuleCat.piIsoPi_inv_kernel_ι (fun m : ℕ => A.obj (op m)) m)
  change (Pi.π (fun m : ℕ => A.obj (op m)) m).hom ((E).inv.hom a) = a m at h
  exact h

/-- The original categorical difference has the existing identity-minus-shift coordinates. -/
theorem moduleRoos_difference_coordinates
    (a : (sequentialProduct A : ModuleCat.{v} R).carrier) :
    (E).hom.hom ((sequentialDifference A).hom a) =
      _root_.LimOne.differenceMap
        (A := fun m : ℕ => (A.obj (op m)).carrier)
        (fun m : ℕ => (A.map (homOfLE (Nat.le_succ m)).op).hom.toAddMonoidHom)
        ((E).hom.hom a) := by
  funext m
  rw [moduleRoos_product_coordinate, _root_.LimOne.differenceMap_apply,
    moduleRoos_product_coordinate, moduleRoos_product_coordinate]
  have h := congrArg
    (fun f : sequentialProduct A ⟶ A.obj (op m) => f.hom a)
    (sequentialDifference_π A m)
  change (Pi.π (fun n : ℕ => A.obj (op n)) m).hom ((sequentialDifference A).hom a) =
    (Pi.π (fun n : ℕ => A.obj (op n)) m).hom a -
      (A.map (homOfLE (Nat.le_succ m)).op).hom
        ((Pi.π (fun n : ℕ => A.obj (op n)) (m + 1)).hom a)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
    LinearMap.sub_apply] using h

/-- Actual epimorphic transitions make the same categorical product difference epi. -/
theorem moduleRoos_difference_epi
    (hA : ∀ m : ℕ, Epi (A.map (homOfLE (Nat.le_succ m)).op)) :
    Epi (sequentialDifference A) := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro b
  have ht (m : ℕ) : Function.Surjective
      (A.map (homOfLE (Nat.le_succ m)).op).hom.toAddMonoidHom :=
    (ModuleCat.epi_iff_surjective _).mp (hA m)
  obtain ⟨a, ha⟩ := _root_.LimOne.differenceMap_surjective
    (A := fun m : ℕ => (A.obj (op m)).carrier)
    (fun m : ℕ => (A.map (homOfLE (Nat.le_succ m)).op).hom.toAddMonoidHom) ht
    ((E).hom.hom b)
  refine ⟨(E).inv.hom a, ?_⟩
  apply (ModuleCat.mono_iff_injective (E).hom).mp inferInstance
  change (E).hom.hom ((sequentialDifference A).hom ((E).inv.hom a)) = (E).hom.hom b
  rw [moduleRoos_difference_coordinates]
  have he : (E).hom.hom ((E).inv.hom a) = a := by
    have h := congrArg
      (fun f : ModuleCat.of R (∀ m : ℕ, A.obj (op m)) ⟶
        ModuleCat.of R (∀ m : ℕ, A.obj (op m)) => f.hom a) (E).inv_hom_id
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h
  rw [he]
  exact ha

/-- The existing original Roos cokernel vanishes; no derived-limit identification is used. -/
theorem moduleRoos_limOne_isZero
    (hA : ∀ m : ℕ, Epi (A.map (homOfLE (Nat.le_succ m)).op)) :
    IsZero (sequentialLimOne A) := by
  letI : Epi (sequentialDifference A) := moduleRoos_difference_epi A hA
  exact isZero_sequentialLimOne_of_epi A

end CategoryTheory.Limits
