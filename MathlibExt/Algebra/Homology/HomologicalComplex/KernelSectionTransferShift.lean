/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.KernelSectionHomotopyHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Native integer-shift coherence of original section kernel transfer

The actual native shift functor carries the original section transfer
through the native comparisons of shifted coefficient kernels. Applying
native homology gives the same diagram in every integer degree.

The shift is the existing native signed complex shift. This statement
does not replace its kernel comparisons or assume a homology comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : CochainComplex C ℤ} (f g : K ⟶ L) (t : L ⟶ K) (ht : t ≫ g = 𝟙 L) (a : ℤ)

local notation "S" => CochainComplex.shiftFunctor C a

/-- The actual integer shift retains the original section transfer
through both original native coefficient-kernel comparisons. -/
theorem kernelSectionTransfer_shift :
    S.map (kernelSectionTransfer f g t ht) ≫ kernelComparison g S =
      kernelComparison f S ≫ kernelSectionTransfer (S.map f) (S.map g) (S.map t)
        (by rw [← S.map_comp, ht, S.map_id]) :=
  kernelSectionTransfer_functor f g t ht S

/-- Native homology reads the same shift/kernel-transfer diagram in
every integer degree, with the actual shift signs retained. -/
theorem kernelSectionTransfer_shift_homology (i : ℤ) :
    homologyMap (S.map (kernelSectionTransfer f g t ht)) i ≫
        homologyMap (kernelComparison g S) i =
      homologyMap (kernelComparison f S) i ≫
        homologyMap (kernelSectionTransfer (S.map f) (S.map g) (S.map t)
          (by rw [← S.map_comp, ht, S.map_id])) i := by
  have h := congrArg (fun m => homologyMap m i) (kernelSectionTransfer_shift f g t ht a)
  simpa only [homologyMap_comp] using h

variable {D : Type*} [Category* D] [Abelian D] (Φ : C ⥤ D) [Φ.Additive]

local notation "A" => CategoryTheory.shiftFunctor (CochainComplex C ℤ) a ⋙
  Φ.mapHomologicalComplex (.up ℤ)
local notation "B" => Φ.mapHomologicalComplex (.up ℤ) ⋙
  CategoryTheory.shiftFunctor (CochainComplex D ℤ) a
local notation "α" => (Φ.mapCochainComplexShiftIso a).hom

/-- The actual native coefficient-functor/shift isomorphism carries
section transfer between both orders of the two original operations. -/
theorem kernelSectionTransfer_functor_shift :
    kernelSectionTransfer (A.map f) (A.map g) (A.map t)
        (by rw [← A.map_comp, ht, A.map_id]) ≫
        kernel.map (A.map g) (B.map g) (α.app K) (α.app L) (α.naturality g) =
      kernel.map (A.map f) (B.map f) (α.app K) (α.app L) (α.naturality f) ≫
        kernelSectionTransfer (B.map f) (B.map g) (B.map t)
          (by rw [← B.map_comp, ht, B.map_id]) :=
  kernelSectionTransfer_natTrans f g t ht A B α

end CochainComplex
