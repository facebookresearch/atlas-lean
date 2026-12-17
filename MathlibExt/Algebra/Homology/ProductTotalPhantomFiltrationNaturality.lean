/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalPhantomTail

/-!
# Coefficient maps on phantom kernels and original graded images

Compatible original cochain and prefix maps induce the original finite
prefix-homology kernel maps. The earned image/kernel charts transport them
to the actual homology filtration and its graded cokernels.

The phantom kernel maps into every filtration piece through the original
kernel comparison. These maps are natural, factor through the next piece,
and have zero image in each graded quotient. No coefficient monomorphism,
preserved intersection or expected comparison square is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "KM" => (M.total (.down ℤ)).unop
local notation "FM" n => productTotalHomologyFiltration M hneg n
local notation "EM" p n => productTotalHomologyImagePrefixKernelIso M hneg p n
local notation "pM" p => productTotalPrefixProjection M hneg (p : ℤ).toNat
local notation "κM" n => productTotalPrefixHomologyComparison M hneg n

/-- The inverse earned image/kernel chart retains the same original filtration inclusion. -/
@[reassoc (attr := simp)]
theorem productTotalHomologyImagePrefixKernelIso_inv_ι (p : OrderDual ℤ) (n : ℤ) :
    (EM p n).inv ≫ (FM n).ι.app p =
      kernel.ι (HomologicalComplex.homologyMap (pM p) n) := by
  rw [← productTotalHomologyImagePrefixKernelIso_hom_ι, Iso.inv_hom_id_assoc]

section CompatibleModels

variable {N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} [N.HasTotal (.down ℤ)]
  (hnegN : ∀ i r : ℤ, r < 0 → IsZero ((N.X i).X r))
  (φ : KM ⟶ (N.total (.down ℤ)).unop)
  (ψ : productTotalNativePrefixFunctor M hneg ⟶ productTotalNativePrefixFunctor N hnegN)
  (hψ : ∀ p : OrderDual ℤ,
    φ ≫ productTotalPrefixProjection N hnegN (p : ℤ).toNat = pM p ≫ ψ.app p)

local notation "FN" n => productTotalHomologyFiltration N hnegN n
local notation "EN" p n => productTotalHomologyImagePrefixKernelIso N hnegN p n
local notation "pN" p => productTotalPrefixProjection N hnegN (p : ℤ).toNat
local notation "Hφ" n => HomologicalComplex.homologyMap φ n

/-- The original coefficient square induces the native finite prefix-homology kernel map. -/
def productTotalHomologyPrefixKernelCoefficientMap (p : OrderDual ℤ) (n : ℤ) :
    kernel (HomologicalComplex.homologyMap (pM p) n) ⟶
      kernel (HomologicalComplex.homologyMap (pN p) n) :=
  kernel.map _ _ (Hφ n) (HomologicalComplex.homologyMap (ψ.app p) n) (by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun g => HomologicalComplex.homologyMap g n) (hψ p).symm)

local notation "kφ" p n =>
  productTotalHomologyPrefixKernelCoefficientMap M hneg hnegN φ ψ hψ p n

/-- The native kernel map retains the original homology coefficient map. -/
@[reassoc (attr := simp)]
theorem productTotalHomologyPrefixKernelCoefficientMap_ι (p : OrderDual ℤ) (n : ℤ) :
    kφ p n ≫ kernel.ι (HomologicalComplex.homologyMap (pN p) n) =
      kernel.ι (HomologicalComplex.homologyMap (pM p) n) ≫ Hφ n :=
  kernel.lift_ι _ _ _

/-- The actual filtration image map uses the earned original kernel charts. -/
def productTotalHomologyFiltrationCoefficientMap (p : OrderDual ℤ) (n : ℤ) :
    (FM n).obj p ⟶ (FN n).obj p :=
  (EM p n).hom ≫ kφ p n ≫ (EN p n).inv

local notation "fφ" p n =>
  productTotalHomologyFiltrationCoefficientMap M hneg hnegN φ ψ hψ p n

/-- Every coefficient image map retains the same original filtration inclusion. -/
@[reassoc (attr := simp)]
theorem productTotalHomologyFiltrationCoefficientMap_ι (p : OrderDual ℤ) (n : ℤ) :
    fφ p n ≫ (FN n).ι.app p = (FM n).ι.app p ≫ Hφ n := by
  simp only [productTotalHomologyFiltrationCoefficientMap, Category.assoc,
    productTotalHomologyImagePrefixKernelIso_inv_ι,
    productTotalHomologyPrefixKernelCoefficientMap_ι,
    productTotalHomologyImagePrefixKernelIso_hom_ι_assoc]

/-- The coefficient map is the original native kernel map in the computed image charts. -/
@[reassoc]
theorem productTotalHomologyFiltrationCoefficientMap_chart (p : OrderDual ℤ) (n : ℤ) :
    fφ p n ≫ (EN p n).hom = (EM p n).hom ≫ kφ p n := by
  simp only [productTotalHomologyFiltrationCoefficientMap, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The original finite-kernel step is natural in the actual coefficient maps. -/
@[reassoc]
theorem productTotalHomologyKernelStep_coefficient (p n : ℤ) :
    kφ (p + 1 : OrderDual ℤ) n ≫ productTotalHomologyKernelStep N hnegN p n =
      productTotalHomologyKernelStep M hneg p n ≫ kφ (p : OrderDual ℤ) n := by
  apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap
    (productTotalPrefixProjection N hnegN p.toNat) n))).mp
  simp only [Category.assoc, productTotalHomologyKernelStep_ι,
    productTotalHomologyKernelStep_ι_assoc,
    productTotalHomologyPrefixKernelCoefficientMap_ι]

/-- The actual filtration step is natural, through its original monic inclusion. -/
@[reassoc]
theorem productTotalHomologyStep_coefficient (p n : ℤ) :
    fφ (p + 1 : OrderDual ℤ) n ≫ productTotalHomologyStep N hnegN p n =
      productTotalHomologyStep M hneg p n ≫ fφ (p : OrderDual ℤ) n := by
  apply (cancel_mono ((FN n).ι.app (p : OrderDual ℤ))).mp
  simp only [Category.assoc, productTotalHomologyStep_comp_ι,
    productTotalHomologyStep_comp_ι_assoc, productTotalHomologyFiltrationCoefficientMap_ι]

/-- The coefficient maps induce the original maps of graded image cokernels. -/
def productTotalHomologyGradedCoefficientMap (p n : ℤ) :
    cokernel (productTotalHomologyStep M hneg p n) ⟶
      cokernel (productTotalHomologyStep N hnegN p n) :=
  cokernel.map _ _ (fφ (p + 1 : OrderDual ℤ) n) (fφ (p : OrderDual ℤ) n)
    (productTotalHomologyStep_coefficient M hneg hnegN φ ψ hψ p n).symm

/-- The actual graded map retains the original graded projection. -/
@[reassoc (attr := simp)]
theorem productTotalHomologyGradedCoefficientMap_π (p n : ℤ) :
    cokernel.π (productTotalHomologyStep M hneg p n) ≫
        productTotalHomologyGradedCoefficientMap M hneg hnegN φ ψ hψ p n =
      fφ (p : OrderDual ℤ) n ≫ cokernel.π (productTotalHomologyStep N hnegN p n) :=
  cokernel.π_desc _ _ _

/-- Native kernel steps give the same coefficient map on their graded cokernels. -/
def productTotalHomologyGradedKernelCoefficientMap (p n : ℤ) :
    cokernel (productTotalHomologyKernelStep M hneg p n) ⟶
      cokernel (productTotalHomologyKernelStep N hnegN p n) :=
  cokernel.map _ _ (kφ (p + 1 : OrderDual ℤ) n) (kφ (p : OrderDual ℤ) n)
    (productTotalHomologyKernelStep_coefficient M hneg hnegN φ ψ hψ p n).symm

/-- The kernel-graded coefficient map retains its actual cokernel projection. -/
@[reassoc (attr := simp)]
theorem productTotalHomologyGradedKernelCoefficientMap_π (p n : ℤ) :
    cokernel.π (productTotalHomologyKernelStep M hneg p n) ≫
        productTotalHomologyGradedKernelCoefficientMap M hneg hnegN φ ψ hψ p n =
      kφ (p : OrderDual ℤ) n ≫ cokernel.π (productTotalHomologyKernelStep N hnegN p n) :=
  cokernel.π_desc _ _ _

/-- The earned graded image/kernel charts are natural under the original coefficient map. -/
theorem productTotalHomologyGradedKernelIso_coefficient (p n : ℤ) :
    productTotalHomologyGradedCoefficientMap M hneg hnegN φ ψ hψ p n ≫
        (productTotalHomologyGradedKernelIso N hnegN p n).hom =
      (productTotalHomologyGradedKernelIso M hneg p n).hom ≫
        productTotalHomologyGradedKernelCoefficientMap M hneg hnegN φ ψ hψ p n := by
  apply (cancel_epi (cokernel.π (productTotalHomologyStep M hneg p n))).mp
  simp only [Category.assoc, productTotalHomologyGradedCoefficientMap_π,
    productTotalHomologyGradedCoefficientMap_π_assoc,
    productTotalHomologyGradedKernelIso_π_hom, productTotalHomologyGradedKernelIso_π_hom_assoc,
    productTotalHomologyFiltrationCoefficientMap_chart_assoc,
    productTotalHomologyGradedKernelCoefficientMap_π,
    productTotalHomologyGradedKernelCoefficientMap_π_assoc]

/-- Original tail images map into the corresponding target image without a Mono assumption. -/
theorem productTotalTailHomologyImage_coefficient_le (p : OrderDual ℤ) (n : ℤ) :
    imageSubobject ((productTotalHomologyToTotal M hneg n).app p ≫ Hφ n) ≤
      imageSubobject ((productTotalHomologyToTotal N hnegN n).app p) := by
  let t := kernel.map (pM p) (pN p) φ (ψ.app p) (hψ p).symm
  have hι : t ≫ kernel.ι (pN p) = kernel.ι (pM p) ≫ φ := kernel.lift_ι _ _ _
  have hh : HomologicalComplex.homologyMap t n ≫
      (productTotalHomologyToTotal N hnegN n).app p =
    (productTotalHomologyToTotal M hneg n).app p ≫ Hφ n := by
    change HomologicalComplex.homologyMap t n ≫
        HomologicalComplex.homologyMap (kernel.ι (pN p)) n =
      HomologicalComplex.homologyMap (kernel.ι (pM p)) n ≫ Hφ n
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun g => HomologicalComplex.homologyMap g n) hι
  rw [← hh]
  exact imageSubobject_comp_le _ _

/-- Pushforward of the original image subobject lies in the corresponding target image. -/
theorem productTotalTailHomologySubobject_coefficient_le (p : OrderDual ℤ) (n : ℤ) :
    (Subobject.«exists» (Hφ n)).obj
        (imageSubobject ((productTotalHomologyToTotal M hneg n).app p)) ≤
      imageSubobject ((productTotalHomologyToTotal N hnegN n).app p) := by
  have hs : imageSubobject ((productTotalHomologyToTotal M hneg n).app p) =
      Subobject.mk ((FM n).ι.app p) := by
    rw [productTotalHomologyFiltration_ι_app]
  rw [hs, Subobject.exists_mk_eq_imageSubobject]
  change imageSubobject ((FM n).ι.app p ≫ Hφ n) ≤ Subobject.mk ((FN n).ι.app p)
  exact imageSubobject_le_mk _ _ (fφ p n)
    (productTotalHomologyFiltrationCoefficientMap_ι M hneg hnegN φ ψ hψ p n)

end CompatibleModels

section Phantom

variable (n : ℤ) [HasLimit (productTotalPrefixHomologyFunctor M hneg n)]

/-- The phantom kernel maps into the actual filtration piece through its native finite kernel. -/
def productTotalPhantomToFiltration (p : OrderDual ℤ) :
    kernel (κM n) ⟶ (FM n).obj p :=
  kernel.map _ (HomologicalComplex.homologyMap (pM p) n) (𝟙 (KM.homology n))
    (limit.π (productTotalPrefixHomologyFunctor M hneg n) p)
    (by simpa only [Category.id_comp] using productTotalPrefixHomologyComparison_π M hneg n p) ≫
      (EM p n).inv

/-- Every phantom-to-image comparison retains the original phantom kernel inclusion. -/
@[reassoc (attr := simp)]
theorem productTotalPhantomToFiltration_ι (p : OrderDual ℤ) :
    productTotalPhantomToFiltration M hneg n p ≫ (FM n).ι.app p = kernel.ι (κM n) := by
  simp only [productTotalPhantomToFiltration, Category.assoc,
    productTotalHomologyImagePrefixKernelIso_inv_ι, kernel.map, kernel.lift_ι, Category.comp_id]

/-- A phantom class factors through the next filtration piece at every integer stage. -/
@[reassoc]
theorem productTotalPhantomToFiltration_step (p : ℤ) :
    productTotalPhantomToFiltration M hneg n (p + 1 : OrderDual ℤ) ≫
        productTotalHomologyStep M hneg p n =
      productTotalPhantomToFiltration M hneg n (p : OrderDual ℤ) := by
  apply (cancel_mono ((FM n).ι.app (p : OrderDual ℤ))).mp
  simp only [Category.assoc, productTotalHomologyStep_comp_ι, productTotalPhantomToFiltration_ι]

/-- The original phantom class has zero image in every actual graded image quotient. -/
theorem productTotalPhantomToFiltration_graded_zero (p : ℤ) :
    productTotalPhantomToFiltration M hneg n (p : OrderDual ℤ) ≫
        cokernel.π (productTotalHomologyStep M hneg p n) = 0 := by
  rw [← productTotalPhantomToFiltration_step M hneg n p, Category.assoc,
    cokernel.condition, comp_zero]

section CompatiblePhantom

variable {N : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} [N.HasTotal (.down ℤ)]
  (hnegN : ∀ i r : ℤ, r < 0 → IsZero ((N.X i).X r))
  [HasLimit (productTotalPrefixHomologyFunctor N hnegN n)]
  (φ : KM ⟶ (N.total (.down ℤ)).unop)
  (ψ : productTotalNativePrefixFunctor M hneg ⟶ productTotalNativePrefixFunctor N hnegN)
  (hψ : ∀ p : OrderDual ℤ,
    φ ≫ productTotalPrefixProjection N hnegN (p : ℤ).toNat = pM p ≫ ψ.app p)

/-- The original phantom-kernel coefficient map commutes with every computed filtration piece. -/
theorem productTotalPhantomToFiltration_naturality (p : OrderDual ℤ) :
    productTotalPrefixHomologyKernelMap M hneg n hnegN φ ψ hψ ≫
        productTotalPhantomToFiltration N hnegN n p =
      productTotalPhantomToFiltration M hneg n p ≫
        productTotalHomologyFiltrationCoefficientMap M hneg hnegN φ ψ hψ p n := by
  apply (cancel_mono ((productTotalHomologyFiltration N hnegN n).ι.app p)).mp
  simp only [Category.assoc, productTotalPhantomToFiltration_ι,
    productTotalHomologyFiltrationCoefficientMap_ι, productTotalPrefixHomologyKernelMap_ι,
    productTotalPhantomToFiltration_ι_assoc]

/-- Original phantom and graded projections retain the actual coefficient-map square. -/
theorem productTotalPhantomToFiltration_graded_naturality (p : ℤ) :
    productTotalPhantomToFiltration M hneg n (p : OrderDual ℤ) ≫
        cokernel.π (productTotalHomologyStep M hneg p n) ≫
          productTotalHomologyGradedCoefficientMap M hneg hnegN φ ψ hψ p n =
      productTotalPrefixHomologyKernelMap M hneg n hnegN φ ψ hψ ≫
        productTotalPhantomToFiltration N hnegN n (p : OrderDual ℤ) ≫
          cokernel.π (productTotalHomologyStep N hnegN p n) := by
  rw [productTotalHomologyGradedCoefficientMap_π]
  simpa only [Category.assoc] using
    congrArg (fun g => g ≫ cokernel.π (productTotalHomologyStep N hnegN p n))
      (productTotalPhantomToFiltration_naturality M hneg n hnegN φ ψ hψ
        (p : OrderDual ℤ)).symm

/-- The image of a phantom coefficient map lies in the target phantom subobject. -/
theorem productTotalPhantomImage_coefficient_le :
    imageSubobject (kernel.ι (κM n) ≫ HomologicalComplex.homologyMap φ n) ≤
      kernelSubobject (productTotalPrefixHomologyComparison N hnegN n) := by
  exact imageSubobject_le_mk _
    (kernel.ι (κM n) ≫ HomologicalComplex.homologyMap φ n)
    (productTotalPrefixHomologyKernelMap M hneg n hnegN φ ψ hψ)
    (productTotalPrefixHomologyKernelMap_ι M hneg n hnegN φ ψ hψ)

/-- Subobject pushforward of the original phantom kernel needs no Mono coefficient map. -/
theorem productTotalPhantomSubobject_coefficient_le :
    (Subobject.«exists» (HomologicalComplex.homologyMap φ n)).obj
        (kernelSubobject (κM n)) ≤
      kernelSubobject (productTotalPrefixHomologyComparison N hnegN n) := by
  change (Subobject.«exists» (HomologicalComplex.homologyMap φ n)).obj
      (Subobject.mk (kernel.ι (κM n))) ≤ _
  rw [Subobject.exists_mk_eq_imageSubobject]
  exact productTotalPhantomImage_coefficient_le M hneg n hnegN φ ψ hψ

/-- The same actual image lies in all target tail images; no preservation of infima is needed. -/
theorem productTotalPhantomImage_coefficient_le_all_tail (p : OrderDual ℤ) :
    imageSubobject (kernel.ι (κM n) ≫ HomologicalComplex.homologyMap φ n) ≤
      imageSubobject ((productTotalHomologyToTotal N hnegN n).app p) :=
  (le_productTotalPrefixHomologyKernel_iff N hnegN n _).mp
    (productTotalPhantomImage_coefficient_le M hneg n hnegN φ ψ hψ) p

end CompatiblePhantom
end Phantom

end HomologicalComplex₂

