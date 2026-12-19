/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ExactLimits
public import MathlibExt.Algebra.Homology.HomotopyCategory.HomComplexAcyclicLimit
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Homology.HomologySequence
public import Lean.Elab.Tactic.Omega

/-!
# Product homology and sequential endpoint comparisons

Exact countable products give the original product homology coordinates.
They identify the kernel and cokernel of the homology difference with
its native sequential limit and lim-one objects, preserving the maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace CategoryTheory.Limits.CochainSequentialMilnorHomology

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasCountableProducts (CochainComplex C ℤ) :=
  CochainComplex.countableProducts_cochainComplex

variable (F : ℕᵒᵖ ⥤ CochainComplex C ℤ)

local instance : HasLimit F := hasLimit_of_sequential_product_and_kernel F

local instance (n : ℤ) : HasLimit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  hasLimit_of_sequential_product_and_kernel _

/-- The product cohomology comparison is obtained from exact countable products. -/
def productHomologyIso (n : ℤ) :
    (sequentialProduct F).homology n ≅
      sequentialProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
by
  letI : (lim (J := Discrete ℕ) (C := C)).PreservesHomology := inferInstance
  exact PreservesProduct.iso (HomologicalComplex.homologyFunctor C (.up ℤ) n)
    (fun k : ℕ => F.obj (op k))

@[reassoc]
theorem productHomologyIso_projection (n : ℤ) (k : ℕ) :
    (productHomologyIso F n).hom ≫
        Pi.π (fun j : ℕ => (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n).obj (op j)) k =
      HomologicalComplex.homologyMap (Pi.π (fun j : ℕ => F.obj (op j)) k) n :=
by
  change piComparison (HomologicalComplex.homologyFunctor C (.up ℤ) n)
      (fun j : ℕ => F.obj (op j)) ≫
        Pi.π (fun j : ℕ => (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n).obj (op j)) k =
    (HomologicalComplex.homologyFunctor C (.up ℤ) n).map
      (Pi.π (fun j : ℕ => F.obj (op j)) k)
  exact piComparison_comp_π _ _ k

/-- The same complex difference is the Roos difference of the original cohomology tower. -/
@[reassoc]
theorem productHomologyIso_difference (n : ℤ) :
    HomologicalComplex.homologyMap (sequentialDifference F) n ≫ (productHomologyIso F n).hom =
      (productHomologyIso F n).hom ≫
        sequentialDifference (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) := by
  apply Pi.hom_ext
  intro k
  let H := HomologicalComplex.homologyFunctor C (.up ℤ) n
  calc
    (HomologicalComplex.homologyMap (sequentialDifference F) n ≫
        (productHomologyIso F n).hom) ≫
          Pi.π (fun j : ℕ => (F ⋙ H).obj (op j)) k =
      H.map (sequentialDifference F ≫ Pi.π (fun j : ℕ => F.obj (op j)) k) := by
        rw [Category.assoc, productHomologyIso_projection, Functor.map_comp]
    _ = H.map (Pi.π (fun j : ℕ => F.obj (op j)) k) -
        H.map (Pi.π (fun j : ℕ => F.obj (op j)) (k + 1)) ≫
          H.map (F.map (homOfLE (Nat.le_succ k)).op) := by
        rw [sequentialDifference_π, Functor.map_sub, Functor.map_comp]
    _ = ((productHomologyIso F n).hom ≫ sequentialDifference (F ⋙ H)) ≫
        Pi.π (fun j : ℕ => (F ⋙ H).obj (op j)) k := by
        simp only [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
          productHomologyIso_projection, productHomologyIso_projection_assoc,
          Functor.comp_map, H, HomologicalComplex.homologyFunctor_map]

/-- The homology difference retains its signed successor-transition coordinates. -/
@[reassoc]
theorem productHomologyDifference_projection (n : ℤ) (k : ℕ) :
    (HomologicalComplex.homologyMap (sequentialDifference F) n ≫
        (productHomologyIso F n).hom) ≫
      Pi.π (fun j : ℕ => (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n).obj (op j)) k =
    HomologicalComplex.homologyMap (Pi.π (fun j : ℕ => F.obj (op j)) k) n -
      HomologicalComplex.homologyMap (Pi.π (fun j : ℕ => F.obj (op j)) (k + 1)) n ≫
        HomologicalComplex.homologyMap (F.map (homOfLE (Nat.le_succ k)).op) n := by
  rw [productHomologyIso_difference, Category.assoc, sequentialDifference_π]
  simp only [Preadditive.comp_sub, Category.assoc, productHomologyIso_projection,
    Functor.comp_map, HomologicalComplex.homologyFunctor_map]

/-- The previous cohomology-difference cokernel is the genuine sequential `lim¹` object. -/
def differenceCokernelIso (n : ℤ) :
    cokernel (HomologicalComplex.homologyMap (sequentialDifference F) n) ≅
      sequentialLimOne (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  cokernel.mapIso _ _ (productHomologyIso F n) (productHomologyIso F n)
    (productHomologyIso_difference F n)

@[reassoc]
theorem differenceCokernelIso_inverse_projection (n : ℤ) :
    sequentialLimOneπ (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) ≫
        (differenceCokernelIso F n).inv =
      (productHomologyIso F n).inv ≫
        cokernel.π (HomologicalComplex.homologyMap (sequentialDifference F) n) := by
  simp only [differenceCokernelIso, sequentialLimOneπ, cokernel.mapIso_inv,
    cokernel.map, cokernel.π_desc]

/-- The current cohomology-difference kernel is the limit of the cohomology tower. -/
def differenceKernelLimitIso (n : ℤ) :
    kernel (HomologicalComplex.homologyMap (sequentialDifference F) n) ≅
      limit (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) :=
  kernel.mapIso _ _ (productHomologyIso F n) (productHomologyIso F n)
      (productHomologyIso_difference F n) ≪≫
    (sequentialLimitKernelIso (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n)).symm

@[reassoc]
theorem differenceKernelLimitIso_toProduct (n : ℤ) :
    (differenceKernelLimitIso F n).hom ≫
        sequentialLimitToProduct (F ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) n) =
      kernel.ι (HomologicalComplex.homologyMap (sequentialDifference F) n) ≫
        (productHomologyIso F n).hom := by
  dsimp only [differenceKernelLimitIso, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, sequentialLimitKernelIso_inv_comp_toProduct]
  simp only [kernel.mapIso_hom, kernel.map, kernel.lift_ι]

end CategoryTheory.Limits.CochainSequentialMilnorHomology
