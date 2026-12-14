/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimit
public import MathlibExt.Algebra.Homology.ProductTotalHomologyFiltration
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Order.Bounds.Basic

/-!
# The phantom kernel of original product-total prefix homology

The original total maps naturally to the limit of its prefix homology diagram.
Its kernel is the greatest lower bound of the original tail homology images.
Only the limit of that particular homology diagram is required; homology is
not assumed to preserve the inverse limit of complexes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uJ vJ

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]

/-- The kernel of a map to a limit is the greatest lower bound of the
kernels of its original projection composites. -/
theorem kernelSubobject_limit_isGLB (F : J ⥤ C) [HasLimit F]
    {A : C} (f : A ⟶ limit F) :
    IsGLB (Set.range (fun j : J => kernelSubobject (f ≫ limit.π F j)))
      (kernelSubobject f) := by
  constructor
  · rintro B ⟨j, rfl⟩
    exact kernelSubobject_comp_le f (limit.π F j)
  · intro B hB
    apply le_kernelSubobject f B
    apply limit.hom_ext
    intro j
    have hj : B ≤ kernelSubobject (f ≫ limit.π F j) := hB _ ⟨j, rfl⟩
    have hz : B.arrow ≫ (f ≫ limit.π F j) = 0 := by
      rw [← Subobject.ofLE_arrow hj, Category.assoc,
        kernelSubobject_arrow_comp, comp_zero]
    simpa only [Category.assoc, zero_comp] using hz

end CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local notation "K" => (M.total (.down ℤ)).unop
local notation "P" => productTotalNativePrefixFunctor M hneg
local notation "H" n => HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ).symm n

/-- The homology diagram of the actual original finite-prefix complexes. -/
def productTotalPrefixHomologyFunctor (n : ℤ) : OrderDual ℤ ⥤ C := P ⋙ H n

/-- The original total homology maps to the chosen prefix-homology limit
through the actual inverse-limit chart of complexes and the mapped limit cone. -/
def productTotalPrefixHomologyComparison (n : ℤ)
    [HasLimit (productTotalPrefixHomologyFunctor M hneg n)] :
    K.homology n ⟶ limit (productTotalPrefixHomologyFunctor M hneg n) :=
  (H n).map (productTotalNativePrefixLimitIso M hneg).inv ≫
    limit.lift (productTotalPrefixHomologyFunctor M hneg n)
      ((H n).mapCone (limit.cone P))

/-- Every limit projection is the original finite-prefix map in homology. -/
@[reassoc (attr := simp)]
theorem productTotalPrefixHomologyComparison_π (n : ℤ)
    [HasLimit (productTotalPrefixHomologyFunctor M hneg n)] (p : OrderDual ℤ) :
    productTotalPrefixHomologyComparison M hneg n ≫
        limit.π (productTotalPrefixHomologyFunctor M hneg n) p =
      HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (p : ℤ).toNat) n := by
  unfold productTotalPrefixHomologyComparison
  rw [Category.assoc, limit.lift_π]
  change (H n).map (productTotalNativePrefixLimitIso M hneg).inv ≫
      (H n).map (limit.π P p) =
    (H n).map (productTotalPrefixProjection M hneg (p : ℤ).toNat)
  rw [← Functor.map_comp, productTotalNativePrefixLimitIso_inv_projection]

/-- The image of each original tail-homology map is the kernel of the
corresponding original prefix-homology projection. -/
theorem productTotalTailHomologyImage_eq_kernelPrefix (p : OrderDual ℤ) (n : ℤ) :
    imageSubobject ((productTotalHomologyToTotal M hneg n).app p) =
      kernelSubobject (HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (p : ℤ).toNat) n) := by
  change Subobject.mk (image.ι ((productTotalHomologyToTotal M hneg n).app p)) =
    Subobject.mk (kernel.ι (HomologicalComplex.homologyMap
      (productTotalPrefixProjection M hneg (p : ℤ).toNat) n))
  rw [← productTotalHomologyFiltration_ι_app]
  exact Subobject.mk_eq_mk_of_comm _ _
    (productTotalHomologyImagePrefixKernelIso M hneg p n)
    (productTotalHomologyImagePrefixKernelIso_hom_ι M hneg p n)

/-- The phantom kernel is the intersection, as a greatest lower bound,
of all original tail homology images. -/
theorem productTotalPrefixHomologyKernel_isGLB (n : ℤ)
    [HasLimit (productTotalPrefixHomologyFunctor M hneg n)] :
    IsGLB (Set.range (fun p : OrderDual ℤ =>
      imageSubobject ((productTotalHomologyToTotal M hneg n).app p)))
      (kernelSubobject (productTotalPrefixHomologyComparison M hneg n)) := by
  have heq :
      (fun p : OrderDual ℤ => kernelSubobject
        (productTotalPrefixHomologyComparison M hneg n ≫
          limit.π (productTotalPrefixHomologyFunctor M hneg n) p)) =
        (fun p : OrderDual ℤ =>
          imageSubobject ((productTotalHomologyToTotal M hneg n).app p)) := by
    funext p
    rw [productTotalPrefixHomologyComparison_π]
    exact (productTotalTailHomologyImage_eq_kernelPrefix M hneg p n).symm
  simpa only [heq] using kernelSubobject_limit_isGLB
    (productTotalPrefixHomologyFunctor M hneg n)
    (productTotalPrefixHomologyComparison M hneg n)

/-- A subobject lies in the phantom kernel exactly when it lies in every
original tail-homology image. -/
theorem le_productTotalPrefixHomologyKernel_iff (n : ℤ)
    [HasLimit (productTotalPrefixHomologyFunctor M hneg n)] (B : Subobject (K.homology n)) :
    B ≤ kernelSubobject (productTotalPrefixHomologyComparison M hneg n) ↔
      ∀ p : OrderDual ℤ, B ≤ imageSubobject
        ((productTotalHomologyToTotal M hneg n).app p) := by
  have h := productTotalPrefixHomologyKernel_isGLB M hneg n
  constructor
  · intro hB p
    exact le_trans hB (h.1 _ ⟨p, rfl⟩)
  · intro hB
    apply h.2
    rintro D ⟨p, rfl⟩
    exact hB p

/-- Original compatible cochain maps commute with the prefix-homology limit comparison. -/
@[reassoc]
theorem productTotalPrefixHomologyComparison_naturality (n : ℤ)
    {N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} [N.HasTotal (.down ℤ)]
    (hnegN : ∀ p q : ℤ, q < 0 → IsZero ((N.X p).X q))
    [HasLimit (productTotalPrefixHomologyFunctor M hneg n)]
    [HasLimit (productTotalPrefixHomologyFunctor N hnegN n)]
    (φ : K ⟶ (N.total (.down ℤ)).unop)
    (ψ : productTotalNativePrefixFunctor M hneg ⟶ productTotalNativePrefixFunctor N hnegN)
    (hψ : ∀ p : OrderDual ℤ,
      φ ≫ productTotalPrefixProjection N hnegN (p : ℤ).toNat =
        productTotalPrefixProjection M hneg (p : ℤ).toNat ≫ ψ.app p) :
    HomologicalComplex.homologyMap φ n ≫ productTotalPrefixHomologyComparison N hnegN n =
      productTotalPrefixHomologyComparison M hneg n ≫
        limMap (Functor.whiskerRight ψ (H n)) := by
  apply limit.hom_ext
  intro p
  simp only [Category.assoc, limMap_π,
    productTotalPrefixHomologyComparison_π, productTotalPrefixHomologyComparison_π_assoc]
  change (H n).map φ ≫ (H n).map
      (productTotalPrefixProjection N hnegN (p : ℤ).toNat) =
    (H n).map (productTotalPrefixProjection M hneg (p : ℤ).toNat) ≫ (H n).map (ψ.app p)
  rw [← Functor.map_comp, ← Functor.map_comp, hψ p]

/-- The comparison square induces the original map between phantom kernels. -/
def productTotalPrefixHomologyKernelMap (n : ℤ)
    {N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} [N.HasTotal (.down ℤ)]
    (hnegN : ∀ p q : ℤ, q < 0 → IsZero ((N.X p).X q))
    [HasLimit (productTotalPrefixHomologyFunctor M hneg n)]
    [HasLimit (productTotalPrefixHomologyFunctor N hnegN n)]
    (φ : K ⟶ (N.total (.down ℤ)).unop)
    (ψ : productTotalNativePrefixFunctor M hneg ⟶ productTotalNativePrefixFunctor N hnegN)
    (hψ : ∀ p : OrderDual ℤ,
      φ ≫ productTotalPrefixProjection N hnegN (p : ℤ).toNat =
        productTotalPrefixProjection M hneg (p : ℤ).toNat ≫ ψ.app p) :
    kernel (productTotalPrefixHomologyComparison M hneg n) ⟶
      kernel (productTotalPrefixHomologyComparison N hnegN n) :=
  kernel.map _ _ (HomologicalComplex.homologyMap φ n)
    (limMap (Functor.whiskerRight ψ (H n)))
    (productTotalPrefixHomologyComparison_naturality M hneg n hnegN φ ψ hψ).symm

/-- The phantom-kernel map retains the original homology morphism and kernel inclusions. -/
@[reassoc (attr := simp)]
theorem productTotalPrefixHomologyKernelMap_ι (n : ℤ)
    {N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} [N.HasTotal (.down ℤ)]
    (hnegN : ∀ p q : ℤ, q < 0 → IsZero ((N.X p).X q))
    [HasLimit (productTotalPrefixHomologyFunctor M hneg n)]
    [HasLimit (productTotalPrefixHomologyFunctor N hnegN n)]
    (φ : K ⟶ (N.total (.down ℤ)).unop)
    (ψ : productTotalNativePrefixFunctor M hneg ⟶ productTotalNativePrefixFunctor N hnegN)
    (hψ : ∀ p : OrderDual ℤ,
      φ ≫ productTotalPrefixProjection N hnegN (p : ℤ).toNat =
        productTotalPrefixProjection M hneg (p : ℤ).toNat ≫ ψ.app p) :
    productTotalPrefixHomologyKernelMap M hneg n hnegN φ ψ hψ ≫
        kernel.ι (productTotalPrefixHomologyComparison N hnegN n) =
      kernel.ι (productTotalPrefixHomologyComparison M hneg n) ≫
        HomologicalComplex.homologyMap φ n := by
  simp only [productTotalPrefixHomologyKernelMap, kernel.map, kernel.lift_ι]

end HomologicalComplex₂
