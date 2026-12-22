/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CyclicCompression
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact functors on cyclic compression

Let C and D be abelian categories and let F : C ⥤ D be additive and preserve
finite limits and finite colimits. For i : X ⟶ X, j : X ⟶ Y and k : Y ⟶ X
with zero consecutive composites, the kernel and cokernel comparisons give
an isomorphism from F of the compressed short complex to the compression
of F.map i, F.map j and F.map k.

This isomorphism preserves the original projection and inclusion and is
natural in commuting maps of the cyclic data. If the three original
consecutive pairs are exact, the mapped compression is short exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.CyclicCompression

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (i : X ⟶ X) (j : X ⟶ Y) (k : Y ⟶ X)
  (hij : i ≫ j = 0) (hjk : j ≫ k = 0) (hki : k ≫ i = 0)

local notation "S" => compressed i j k hij hjk hki
local notation "SF" => compressed (F.map i) (F.map j) (F.map k)
  (by rw [← F.map_comp, hij, F.map_zero])
  (by rw [← F.map_comp, hjk, F.map_zero])
  (by rw [← F.map_comp, hki, F.map_zero])

/-- For an exact additive F between abelian categories, cyclic maps
i : X ⟶ X, j : X ⟶ Y and k : Y ⟶ X with zero consecutive composites
have this compression comparison through the preserved cokernel and kernel. -/
def mapFunctorIso : S.map F ≅ SF :=
  ShortComplex.isoMk (PreservesCokernel.iso F i) (Iso.refl (F.obj Y))
    (PreservesKernel.iso F i) (by
      apply (cancel_epi (F.map (cokernel.π i))).1
      simp only [Category.assoc, PreservesCokernel.π_iso_hom_assoc,
        cokernel.π_desc, Category.comp_id]
      rw [← F.map_comp, cokernel.π_desc]) (by
      apply (cancel_mono (kernel.ι (F.map i))).1
      simp only [Category.assoc, Category.id_comp, kernel.lift_ι,
        PreservesKernel.iso_hom, kernelComparison_comp_ι]
      rw [← F.map_comp, kernel.lift_ι])

/-- The middle component of the compression comparison is the identity of F.obj Y. -/
theorem mapFunctorIso_middle :
    (mapFunctorIso F i j k hij hjk hki).hom.τ₂ = 𝟙 (F.obj Y) := rfl

/-- The left component retains F of the original cokernel projection. -/
@[reassoc]
theorem mapFunctorIso_π :
    F.map (cokernel.π i) ≫ (mapFunctorIso F i j k hij hjk hki).hom.τ₁ =
      cokernel.π (F.map i) :=
  PreservesCokernel.π_iso_hom F i

/-- The right component retains F of the original kernel inclusion. -/
@[reassoc]
theorem mapFunctorIso_ι :
    (mapFunctorIso F i j k hij hjk hki).hom.τ₃ ≫ kernel.ι (F.map i) =
      F.map (kernel.ι i) := by
  change (PreservesKernel.iso F i).hom ≫ kernel.ι (F.map i) = _
  rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]

variable {X' Y' : C} (i' : X' ⟶ X') (j' : X' ⟶ Y') (k' : Y' ⟶ X')
  (hij' : i' ≫ j' = 0) (hjk' : j' ≫ k' = 0) (hki' : k' ≫ i' = 0)
  (α : X ⟶ X') (β : Y ⟶ Y')
  (hi : i ≫ α = α ≫ i') (hj : j ≫ β = α ≫ j') (hk : k ≫ α = β ≫ k')

local notation "SF'" => compressed (F.map i') (F.map j') (F.map k')
  (by rw [← F.map_comp, hij', F.map_zero])
  (by rw [← F.map_comp, hjk', F.map_zero])
  (by rw [← F.map_comp, hki', F.map_zero])

/-- Maps α : X ⟶ X' and β : Y ⟶ Y' respecting i, j and k give the
coefficient-image compressed map, with middle component F.map β. -/
def mapFunctorMap : SF ⟶ SF' :=
  map (F.map i) (F.map j) (F.map k)
    (by rw [← F.map_comp, hij, F.map_zero])
    (by rw [← F.map_comp, hjk, F.map_zero])
    (by rw [← F.map_comp, hki, F.map_zero])
    (F.map i') (F.map j') (F.map k')
    (by rw [← F.map_comp, hij', F.map_zero])
    (by rw [← F.map_comp, hjk', F.map_zero])
    (by rw [← F.map_comp, hki', F.map_zero])
    (F.map α) (F.map β)
    (by rw [← F.map_comp, hi, F.map_comp])
    (by rw [← F.map_comp, hj, F.map_comp])
    (by rw [← F.map_comp, hk, F.map_comp])

/-- The preserved kernel and cokernel charts commute with the compressed
map of the original cyclic data under F. -/
theorem mapFunctorIso_naturality :
    F.mapShortComplex.map (map i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk) ≫
        (mapFunctorIso F i' j' k' hij' hjk' hki').hom =
      (mapFunctorIso F i j k hij hjk hki).hom ≫
        mapFunctorMap F i j k hij hjk hki i' j' k' hij' hjk' hki' α β hi hj hk := by
  apply Hom.ext
  · change F.map (cokernel.map i i' α α hi) ≫ (PreservesCokernel.iso F i').hom =
      (PreservesCokernel.iso F i).hom ≫
        cokernel.map (F.map i) (F.map i') (F.map α) (F.map α)
          (by rw [← F.map_comp, hi, F.map_comp])
    apply (cancel_mono (PreservesCokernel.iso F i').inv).1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h : cokernel.map (F.map i) (F.map i') (F.map α) (F.map α)
        (by rw [← F.map_comp, hi, F.map_comp]) ≫ (PreservesCokernel.iso F i').inv =
        (PreservesCokernel.iso F i).inv ≫ F.map (cokernel.map i i' α α hi) := by
      simpa only [PreservesCokernel.iso_inv] using
        cokernel_map_comp_cokernelComparison (f := i) (G := F) i' α α hi
    rw [h]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  · change F.map β ≫ 𝟙 (F.obj Y') = 𝟙 (F.obj Y) ≫ F.map β
    simp only [Category.comp_id, Category.id_comp]
  · change F.map (kernel.map i i' α α hi) ≫ (PreservesKernel.iso F i').hom =
      (PreservesKernel.iso F i).hom ≫
        kernel.map (F.map i) (F.map i') (F.map α) (F.map α)
          (by rw [← F.map_comp, hi, F.map_comp])
    simpa only [PreservesKernel.iso_hom] using
      (kernelComparison_comp_kernel_map (f := i) (G := F) i' α α hi).symm

/-- If the original pairs (i,j), (j,k) and (k,i) are exact, an exact
additive F takes their cyclic data to a short exact mapped compression. -/
theorem shortExact_mapped
    (h₁ : (ShortComplex.mk i j hij).Exact)
    (h₂ : (ShortComplex.mk j k hjk).Exact)
    (h₃ : (ShortComplex.mk k i hki).Exact) : SF.ShortExact :=
  ShortComplex.shortExact_of_iso (mapFunctorIso F i j k hij hjk hki)
    ((shortExact i j k hij hjk hki h₁ h₂ h₃).map_of_exact F)

end CategoryTheory.ShortComplex.CyclicCompression
