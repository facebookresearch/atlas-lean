/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalNativeTail
public import MathlibExt.Algebra.Homology.CountableProductPrefixExact
public import MathlibExt.Algebra.Homology.HomologicalComplex.HomologyImageKernelNaturality
public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
meta import Lean.Elab.Tactic.Omega

/-!
# The decreasing homology filtration of the original product total

The actual unop total of a bicomplex vanishing in negative second degrees
has its computed integer-indexed tail and prefix diagrams. Applying homology
to the tail inclusions and the native image functor constructs a decreasing
filtration on the homology of that same total.

The native short exact prefix rows identify this image filtration naturally
with the kernels of the prefix homology maps. The steps are the actual
filtration maps and have a computed kernel-map presentation; their graded
cokernels retain that presentation. No product preservation by a coefficient
functor, upper column bound or convergence premise is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

local instance productTotalHomologyFamily_hasProduct (n : ℤ) :
    HasProduct (productTotalNatFamily M n) := productTotalNatHasProduct M hneg n

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hrow" => productTotalNatDifferential_rows M hneg

/-- The computed finite prefix of the actual original unop total. -/
abbrev productTotalPrefixComplex (N : ℕ) : HomologicalComplex C (ComplexShape.down ℤ).symm :=
  HomologicalComplex.countableProductPrefix K X χ b a hrow N

/-- The original native prefix projection, with the internally earned coordinates. -/
abbrev productTotalPrefixProjection (N : ℕ) : K ⟶ productTotalPrefixComplex M hneg N :=
  HomologicalComplex.countableProductPrefixProjection K X χ b a hrow N

private theorem dualPrefixIndex_le {p q : OrderDual ℤ} (f : p ⟶ q) :
    (q : ℤ).toNat ≤ (p : ℤ).toNat := by
  have h : (q : ℤ) ≤ (p : ℤ) := leOfHom f
  omega

/-- Every integer stage retains its original finite-prefix restriction. -/
def productTotalPrefixFunctor : OrderDual ℤ ⥤ HomologicalComplex C (ComplexShape.down ℤ).symm where
  obj p := productTotalPrefixComplex M hneg (p : ℤ).toNat
  map {p q} f := HomologicalComplex.countableProductPrefixRestriction K X χ b a hrow
    (q : ℤ).toNat (p : ℤ).toNat (by exact dualPrefixIndex_le f)
  map_id p := by
    apply (cancel_epi (productTotalPrefixProjection M hneg (p : ℤ).toNat)).1
    simpa only [Category.comp_id] using
      HomologicalComplex.countableProductPrefixProjection_restriction K X χ b a hrow
        (p : ℤ).toNat (p : ℤ).toNat (by exact dualPrefixIndex_le (𝟙 p))
  map_comp {p q r} f g := by
    apply (cancel_epi (productTotalPrefixProjection M hneg (p : ℤ).toNat)).1
    simp only [Category.assoc,
      HomologicalComplex.countableProductPrefixProjection_restriction,
      HomologicalComplex.countableProductPrefixProjection_restriction_assoc]

/-- The original native inclusions of all product tails into the same total. -/
def productTotalTailToTotal : productTotalNativeTailFunctor M hneg ⟶
    (Functor.const (OrderDual ℤ)).obj K where
  app p := kernel.ι (productTotalPrefixProjection M hneg (p : ℤ).toNat)
  naturality {p q} f := by
    change HomologicalComplex.countableProductTailMap K X χ b a hrow
        (q : ℤ).toNat (p : ℤ).toNat (by exact dualPrefixIndex_le f) ≫
        kernel.ι (productTotalPrefixProjection M hneg (q : ℤ).toNat) =
      kernel.ι (productTotalPrefixProjection M hneg (p : ℤ).toNat) ≫ 𝟙 K
    simpa only [Category.comp_id] using HomologicalComplex.countableProductTailMap_ι
      K X χ b a hrow (q : ℤ).toNat (p : ℤ).toNat (by exact dualPrefixIndex_le f)

/-- The original prefix projections form a natural transformation from the total. -/
def productTotalPrefixProjections : (Functor.const (OrderDual ℤ)).obj K ⟶
    productTotalPrefixFunctor M hneg where
  app p := productTotalPrefixProjection M hneg (p : ℤ).toNat
  naturality {p q} f := by
    simpa only [Category.id_comp] using
      (HomologicalComplex.countableProductPrefixProjection_restriction K X χ b a hrow
        (q : ℤ).toNat (p : ℤ).toNat (by exact dualPrefixIndex_le f)).symm

/-- The actual integer-indexed short exact rows, using the native functor equivalence. -/
def productTotalPrefixSequenceFunctor :
    OrderDual ℤ ⥤ ShortComplex (HomologicalComplex C (ComplexShape.down ℤ).symm) :=
  (ShortComplex.functorEquivalence (OrderDual ℤ)
    (HomologicalComplex C (ComplexShape.down ℤ).symm)).functor.obj
      (ShortComplex.mk (productTotalTailToTotal M hneg) (productTotalPrefixProjections M hneg)
        (by
          apply NatTrans.ext
          funext p
          exact kernel.condition (productTotalPrefixProjection M hneg (p : ℤ).toNat)))

theorem productTotalPrefixSequenceFunctor_obj (p : OrderDual ℤ) :
    (productTotalPrefixSequenceFunctor M hneg).obj p =
      HomologicalComplex.countableProductPrefixSequence K X χ b a hrow (p : ℤ).toNat := rfl

theorem productTotalPrefixSequenceFunctor_shortExact (p : OrderDual ℤ) :
    ((productTotalPrefixSequenceFunctor M hneg).obj p).ShortExact := by
  rw [productTotalPrefixSequenceFunctor_obj]
  exact HomologicalComplex.countableProductPrefixSequence_shortExact
    K X χ b a hrow (p : ℤ).toNat

theorem productTotalPrefixSequenceFunctor_map_τ₂ {p q : OrderDual ℤ} (f : p ⟶ q) :
    ((productTotalPrefixSequenceFunctor M hneg).map f).τ₂ = 𝟙 K := rfl

/-- The original tail homology maps into the homology of the same unop total. -/
def productTotalHomologyToTotal (n : ℤ) :
    productTotalNativeTailFunctor M hneg ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ).symm n ⟶
      (Functor.const (OrderDual ℤ)).obj (K.homology n) where
  app p := HomologicalComplex.homologyMap
    (kernel.ι (productTotalPrefixProjection M hneg (p : ℤ).toNat)) n
  naturality {p q} f := by
    change HomologicalComplex.homologyMap ((productTotalNativeTailFunctor M hneg).map f) n ≫
        HomologicalComplex.homologyMap
          (kernel.ι (productTotalPrefixProjection M hneg (q : ℤ).toNat)) n =
      HomologicalComplex.homologyMap
        (kernel.ι (productTotalPrefixProjection M hneg (p : ℤ).toNat)) n ≫ 𝟙 _
    have h := (productTotalTailToTotal M hneg).naturality f
    change (productTotalNativeTailFunctor M hneg).map f ≫
        kernel.ι (productTotalPrefixProjection M hneg (q : ℤ).toNat) =
      kernel.ι (productTotalPrefixProjection M hneg (p : ℤ).toNat) ≫ 𝟙 K at h
    rw [Category.comp_id] at h
    rw [← HomologicalComplex.homologyMap_comp, h, Category.comp_id]

/-- The original homology maps as a diagram over total homology. -/
def productTotalHomologyOverFunctor (n : ℤ) : OrderDual ℤ ⥤ Over (K.homology n) :=
  (productTotalNativeTailFunctor M hneg ⋙
      HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ).symm n).toOver _
    (fun p => (productTotalHomologyToTotal M hneg n).app p)
    (fun f => by simpa only [Category.comp_id] using
      (productTotalHomologyToTotal M hneg n).naturality f)

/-- The decreasing image filtration is constructed by the native image functor. -/
def productTotalHomologyFiltration (n : ℤ) : Filtration (K.homology n) (OrderDual ℤ) where
  toMonoOver := productTotalHomologyOverFunctor M hneg n ⋙ MonoOver.image

@[simp]
theorem productTotalHomologyFiltration_ι_app (p : OrderDual ℤ) (n : ℤ) :
    (productTotalHomologyFiltration M hneg n).ι.app p =
      image.ι ((productTotalHomologyToTotal M hneg n).app p) := rfl

/-- The actual filtration piece is the kernel of the original prefix homology map. -/
def productTotalHomologyImagePrefixKernelIso (p : OrderDual ℤ) (n : ℤ) :
    (productTotalHomologyFiltration M hneg n).obj p ≅
      kernel (HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (p : ℤ).toNat) n) :=
  (HomologicalComplex.homologyImageKernelNatIso (productTotalPrefixSequenceFunctor M hneg) n
    (productTotalPrefixSequenceFunctor_shortExact M hneg)).app p

@[reassoc]
theorem productTotalHomologyImagePrefixKernelIso_hom_ι (p : OrderDual ℤ) (n : ℤ) :
    (productTotalHomologyImagePrefixKernelIso M hneg p n).hom ≫
        kernel.ι (HomologicalComplex.homologyMap
          (productTotalPrefixProjection M hneg (p : ℤ).toNat) n) =
      (productTotalHomologyFiltration M hneg n).ι.app p :=
  HomologicalComplex.homologyImageKernelNatIso_hom_ι
    (productTotalPrefixSequenceFunctor M hneg) n
    (productTotalPrefixSequenceFunctor_shortExact M hneg) p

@[reassoc]
theorem productTotalHomologyKernelDiagram_map_ι (n : ℤ) {p q : OrderDual ℤ} (f : p ⟶ q) :
    (HomologicalComplex.homologyPrefixKernelDiagram
        (productTotalPrefixSequenceFunctor M hneg) n).map f ≫
        kernel.ι (HomologicalComplex.homologyMap
          (productTotalPrefixProjection M hneg (q : ℤ).toNat) n) =
      kernel.ι (HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (p : ℤ).toNat) n) := by
  simp only [HomologicalComplex.homologyPrefixKernelDiagram, kernel.map, kernel.lift_ι,
    productTotalPrefixSequenceFunctor_map_τ₂, HomologicalComplex.homologyMap_id,
    Category.comp_id]

/-- The image and prefix-kernel presentations agree naturally at every integer stage. -/
def productTotalHomologyPrefixKernelNatIso (n : ℤ) :
    (productTotalHomologyFiltration M hneg n).diagram ≅
      HomologicalComplex.homologyPrefixKernelDiagram
        (productTotalPrefixSequenceFunctor M hneg) n :=
  NatIso.ofComponents (fun p => productTotalHomologyImagePrefixKernelIso M hneg p n)
    (by
      intro p q f
      apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (q : ℤ).toNat) n))).1
      have h := (productTotalHomologyFiltration M hneg n).ι.naturality f
      simpa only [Category.assoc, productTotalHomologyImagePrefixKernelIso_hom_ι,
        productTotalHomologyKernelDiagram_map_ι, Category.comp_id] using h)

/-- The integer successor arrow of the decreasing filtration. -/
def productTotalHomologyStepIndex (p : ℤ) : (p + 1 : OrderDual ℤ) ⟶ (p : OrderDual ℤ) :=
  homOfLE (by change p ≤ p + 1; omega)

/-- The step is the actual native filtration map, rather than supplied data. -/
def productTotalHomologyStep (p n : ℤ) :
    (productTotalHomologyFiltration M hneg n).obj (p + 1 : OrderDual ℤ) ⟶
      (productTotalHomologyFiltration M hneg n).obj (p : OrderDual ℤ) :=
  (productTotalHomologyFiltration M hneg n).diagram.map (productTotalHomologyStepIndex p)

@[reassoc]
theorem productTotalHomologyStep_comp_ι (p n : ℤ) :
    productTotalHomologyStep M hneg p n ≫
        (productTotalHomologyFiltration M hneg n).ι.app (p : OrderDual ℤ) =
      (productTotalHomologyFiltration M hneg n).ι.app (p + 1 : OrderDual ℤ) := by
  simpa only [productTotalHomologyStep, Category.comp_id] using
    (productTotalHomologyFiltration M hneg n).ι.naturality (productTotalHomologyStepIndex p)

instance productTotalHomologyStep_mono (p n : ℤ) : Mono (productTotalHomologyStep M hneg p n) := by
  haveI : Mono (productTotalHomologyStep M hneg p n ≫
      (productTotalHomologyFiltration M hneg n).ι.app (p : OrderDual ℤ)) := by
    rw [productTotalHomologyStep_comp_ι]
    infer_instance
  exact mono_of_mono (productTotalHomologyStep M hneg p n)
    ((productTotalHomologyFiltration M hneg n).ι.app (p : OrderDual ℤ))

/-- The computed kernel map of the original prefix restriction in homology. -/
def productTotalHomologyKernelStep (p n : ℤ) :
    kernel (HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (p + 1).toNat) n) ⟶
      kernel (HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg p.toNat) n) :=
  kernel.map _ _ (𝟙 _) (HomologicalComplex.homologyMap
    ((productTotalPrefixFunctor M hneg).map (productTotalHomologyStepIndex p)) n)
    (by
      have h := (productTotalPrefixProjections M hneg).naturality (productTotalHomologyStepIndex p)
      change 𝟙 K ≫ productTotalPrefixProjection M hneg p.toNat =
        productTotalPrefixProjection M hneg (p + 1).toNat ≫
          (productTotalPrefixFunctor M hneg).map (productTotalHomologyStepIndex p) at h
      rw [Category.id_comp] at h
      rw [← HomologicalComplex.homologyMap_comp, h.symm, Category.id_comp])

@[reassoc]
theorem productTotalHomologyKernelStep_ι (p n : ℤ) :
    productTotalHomologyKernelStep M hneg p n ≫
        kernel.ι (HomologicalComplex.homologyMap
          (productTotalPrefixProjection M hneg p.toNat) n) =
      kernel.ι (HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (p + 1).toNat) n) := by
  simp only [productTotalHomologyKernelStep, kernel.map, kernel.lift_ι, Category.comp_id]

/-- The earned filtration step has exactly its original prefix-kernel presentation. -/
@[reassoc]
theorem productTotalHomologyStep_kernel (p n : ℤ) :
    productTotalHomologyStep M hneg p n ≫
        (productTotalHomologyImagePrefixKernelIso M hneg (p : OrderDual ℤ) n).hom =
      (productTotalHomologyImagePrefixKernelIso M hneg (p + 1 : OrderDual ℤ) n).hom ≫
        productTotalHomologyKernelStep M hneg p n := by
  have hmap : (HomologicalComplex.homologyPrefixKernelDiagram
      (productTotalPrefixSequenceFunctor M hneg) n).map (productTotalHomologyStepIndex p) =
      productTotalHomologyKernelStep M hneg p n := by
    apply (cancel_mono (kernel.ι (HomologicalComplex.homologyMap
      (productTotalPrefixProjection M hneg p.toNat) n))).1
    rw [productTotalHomologyKernelDiagram_map_ι, productTotalHomologyKernelStep_ι]
  have h := (productTotalHomologyPrefixKernelNatIso M hneg n).hom.naturality
    (productTotalHomologyStepIndex p)
  change productTotalHomologyStep M hneg p n ≫
      (productTotalHomologyImagePrefixKernelIso M hneg (p : OrderDual ℤ) n).hom =
    (productTotalHomologyImagePrefixKernelIso M hneg (p + 1 : OrderDual ℤ) n).hom ≫
      (HomologicalComplex.homologyPrefixKernelDiagram
        (productTotalPrefixSequenceFunctor M hneg) n).map (productTotalHomologyStepIndex p) at h
  rwa [hmap] at h

/-- The graded cokernel is the cokernel of the computed prefix-kernel step. -/
def productTotalHomologyGradedKernelIso (p n : ℤ) :
    cokernel (productTotalHomologyStep M hneg p n) ≅
      cokernel (productTotalHomologyKernelStep M hneg p n) :=
  cokernel.mapIso _ _
    (productTotalHomologyImagePrefixKernelIso M hneg (p + 1 : OrderDual ℤ) n)
    (productTotalHomologyImagePrefixKernelIso M hneg (p : OrderDual ℤ) n)
    (productTotalHomologyStep_kernel M hneg p n)

@[reassoc]
theorem productTotalHomologyGradedKernelIso_π_hom (p n : ℤ) :
    cokernel.π (productTotalHomologyStep M hneg p n) ≫
        (productTotalHomologyGradedKernelIso M hneg p n).hom =
      (productTotalHomologyImagePrefixKernelIso M hneg (p : OrderDual ℤ) n).hom ≫
        cokernel.π (productTotalHomologyKernelStep M hneg p n) := by
  simp only [productTotalHomologyGradedKernelIso, cokernel.mapIso_hom, cokernel.map,
    cokernel.π_desc]

end HomologicalComplex₂
