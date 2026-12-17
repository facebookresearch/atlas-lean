/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.ProductTotalNativeIntegerPages
public import MathlibExt.Algebra.Homology.CountableProductBandNaturality
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Tactic

/-! # The original finite-window homology, leading-image and kernel towers -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "hr" => productTotalNatDifferential_rows M hneg

/-- The original finite windows are an inverse diagram with their actual interval maps. -/
def productTotalWindowComplexFunctor (p : ℕ) : OrderDual ℕ ⥤ CochainComplex C ℤ := by
  letI : ∀ n, HasProduct (X n) := fun n => productTotalNatHasProduct M hneg n
  exact
    { obj := fun r => productTotalNativeBand M hneg p (p + (r : ℕ) + 1)
      map := fun {r s} f => countableProductBandIntervalMap K X χ b a hr
        p (p + (r : ℕ) + 1) (by omega) p (p + (s : ℕ) + 1) (by omega)
        (le_rfl) (by have h : (s : ℕ) ≤ (r : ℕ) := leOfHom f; omega)
      map_id := by
        intro r
        exact countableProductBandIntervalMap_id K X χ b a hr p (p + (r : ℕ) + 1) (by omega)
      map_comp := by
        intro r s t f g
        have h₁ : (s : ℕ) ≤ (r : ℕ) := leOfHom f
        have h₂ : (t : ℕ) ≤ (s : ℕ) := leOfHom g
        exact (countableProductBandIntervalMap_comp K X χ b a hr
          p (p + (r : ℕ) + 1) (by omega) p (p + (s : ℕ) + 1) (by omega)
          (le_rfl) (by omega) p (p + (t : ℕ) + 1) (by omega) (le_rfl) (by omega)).symm }

/-- The actual finite-window homology tower in the original total degree. -/
def productTotalWindowHomologyFunctor (p : ℕ) (n : ℤ) : OrderDual ℕ ⥤ C :=
  productTotalWindowComplexFunctor M hneg p ⋙ homologyFunctor C (.up ℤ) n

/-- Every original finite window projects to the original leading one-column band. -/
def productTotalWindowLeadingComplexProjection (p : ℕ) :
    productTotalWindowComplexFunctor M hneg p ⟶
      (Functor.const (OrderDual ℕ)).obj (productTotalOneBand M hneg p) := by
  letI : ∀ n, HasProduct (X n) := fun n => productTotalNatHasProduct M hneg n
  exact
    { app := fun r => countableProductBandIntervalMap K X χ b a hr
        p (p + (r : ℕ) + 1) (by omega) p (p + 1) (by omega) (le_rfl) (by omega)
      naturality := by
        intro r s f
        have h : (s : ℕ) ≤ (r : ℕ) := leOfHom f
        simp only [Functor.const_map, Category.comp_id]
        exact countableProductBandIntervalMap_comp K X χ b a hr
          p (p + (r : ℕ) + 1) (by omega) p (p + (s : ℕ) + 1) (by omega)
          (le_rfl) (by omega) p (p + 1) (by omega) (le_rfl) (by omega) }

/-- The leading map is the ORIGINAL finite-window homology projection into the
same original one-column homology object. -/
def productTotalWindowLeadingHomologyProjection (p : ℕ) (n : ℤ) :
    productTotalWindowHomologyFunctor M hneg p n ⟶
      (Functor.const (OrderDual ℕ)).obj ((productTotalOneBand M hneg p).homology n) where
  app r := homologyMap ((productTotalWindowLeadingComplexProjection M hneg p).app r) n
  naturality r s f := by
    have h := congrArg (fun g => (homologyFunctor C (.up ℤ) n).map g)
      ((productTotalWindowLeadingComplexProjection M hneg p).naturality f)
    simpa only [Functor.map_comp, Functor.const_map, Functor.map_id,
      Category.comp_id] using h

/-- The arrow tower retains the actual window map and the identity on the original
leading homology object. -/
def productTotalWindowLeadingArrowFunctor (p : ℕ) (n : ℤ) : OrderDual ℕ ⥤ Arrow C where
  obj r := Arrow.mk ((productTotalWindowLeadingHomologyProjection M hneg p n).app r)
  map {r s} f := Arrow.homMk
    ((productTotalWindowHomologyFunctor M hneg p n).map f) (𝟙 _)
    (by simpa only [Functor.const_map] using
      (productTotalWindowLeadingHomologyProjection M hneg p n).naturality f)
  map_id r := by ext <;> simp
  map_comp f g := by ext <;> simp [Functor.map_comp]

/-- The native image objects form the ACTUAL leading-image inverse tower. -/
def productTotalWindowImageFunctor (p : ℕ) (n : ℤ) : OrderDual ℕ ⥤ C :=
  productTotalWindowLeadingArrowFunctor M hneg p n ⋙ Abelian.im

/-- The native kernels form the ACTUAL finite-window-to-leading-class kernel tower. -/
def productTotalWindowKernelFunctor (p : ℕ) (n : ℤ) : OrderDual ℕ ⥤ C :=
  productTotalWindowLeadingArrowFunctor M hneg p n ⋙ ker

/-- Every image inclusion lies in the same original leading homology object. -/
def productTotalWindowImageInclusion (p : ℕ) (n : ℤ) :
    productTotalWindowImageFunctor M hneg p n ⟶
      (Functor.const (OrderDual ℕ)).obj ((productTotalOneBand M hneg p).homology n) where
  app r := Abelian.image.ι ((productTotalWindowLeadingHomologyProjection M hneg p n).app r)
  naturality r s f := by
    simp [productTotalWindowImageFunctor, productTotalWindowLeadingArrowFunctor,
      Abelian.im, Category.assoc]

/-- The original window-to-image factorization is a natural epimorphic projection. -/
def productTotalWindowImageProjection (p : ℕ) (n : ℤ) :
    productTotalWindowHomologyFunctor M hneg p n ⟶ productTotalWindowImageFunctor M hneg p n where
  app r := Abelian.factorThruImage
    ((productTotalWindowLeadingHomologyProjection M hneg p n).app r)
  naturality r s f := by
    apply (cancel_mono (Abelian.image.ι
      ((productTotalWindowLeadingHomologyProjection M hneg p n).app s))).1
    simp only [Category.assoc, Abelian.image.fac]
    rw [(productTotalWindowImageInclusion M hneg p n).naturality]
    simpa only [Category.assoc, Abelian.image.fac, Functor.const_map, Category.comp_id] using
      (productTotalWindowLeadingHomologyProjection M hneg p n).naturality f

/-- The actual image factorization retains the original leading projection. -/
theorem productTotalWindowImageProjection_inclusion (p : ℕ) (n : ℤ) :
    productTotalWindowImageProjection M hneg p n ≫ productTotalWindowImageInclusion M hneg p n =
      productTotalWindowLeadingHomologyProjection M hneg p n := by
  ext r
  exact Abelian.image.fac _

/-- The actual finite-window-to-image epimorphisms form an arrow functor. -/
def productTotalWindowImageArrowFunctor (p : ℕ) (n : ℤ) : OrderDual ℕ ⥤ Arrow C where
  obj r := Arrow.mk ((productTotalWindowImageProjection M hneg p n).app r)
  map {r s} f := Arrow.homMk
    ((productTotalWindowHomologyFunctor M hneg p n).map f)
    ((productTotalWindowImageFunctor M hneg p n).map f)
    ((productTotalWindowImageProjection M hneg p n).naturality f)
  map_id r := by ext <;> simp
  map_comp f g := by ext <;> simp [Functor.map_comp]

/-- This is the actual kernel tower governing coherent lifts of original infinity
leading images. It is not a degree-tail or augmentation-cokernel tower. -/
def productTotalWindowImageLiftKernelFunctor (p : ℕ) (n : ℤ) : OrderDual ℕ ⥤ C :=
  productTotalWindowImageArrowFunctor M hneg p n ⋙ ker

/-- The original kernel inclusions form a natural transformation into window homology. -/
def productTotalWindowImageLiftKernelInclusion (p : ℕ) (n : ℤ) :
    productTotalWindowImageLiftKernelFunctor M hneg p n ⟶
      productTotalWindowHomologyFunctor M hneg p n where
  app r := kernel.ι ((productTotalWindowImageProjection M hneg p n).app r)
  naturality r s f := by
    simp [productTotalWindowImageLiftKernelFunctor, productTotalWindowImageArrowFunctor, ker]

/-- Every original lift-kernel element has zero original leading image. -/
theorem productTotalWindowImageLiftKernelInclusion_projection (p : ℕ) (n : ℤ) :
    productTotalWindowImageLiftKernelInclusion M hneg p n ≫
        productTotalWindowImageProjection M hneg p n = 0 := by
  ext r
  exact kernel.condition _

/-- Each actual finite-window-to-image projection is epic, before any limit comparison. -/
instance productTotalWindowImageProjection_epi (p : ℕ) (n : ℤ) (r : OrderDual ℕ) :
    Epi ((productTotalWindowImageProjection M hneg p n).app r) := by
  change Epi (Abelian.factorThruImage
    ((productTotalWindowLeadingHomologyProjection M hneg p n).app r))
  infer_instance

/-- The actual finite lift kernel, window homology and leading image form the native
kernel short complex of the original epimorphic image factorization. -/
def productTotalWindowImageLiftShortComplex (p : ℕ) (n : ℤ) (r : OrderDual ℕ) :
    ShortComplex C :=
  ShortComplex.kernelSequence ((productTotalWindowImageProjection M hneg p n).app r)

/-- Each finite lift-kernel/image sequence is short exact by the native kernel sequence
and the actual image epimorphism. No inverse-limit exactness is asserted. -/
theorem productTotalWindowImageLiftShortComplex_shortExact
    (p : ℕ) (n : ℤ) (r : OrderDual ℕ) :
    (productTotalWindowImageLiftShortComplex M hneg p n r).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := by dsimp [productTotalWindowImageLiftShortComplex]; infer_instance
  epi_g := by dsimp [productTotalWindowImageLiftShortComplex]; infer_instance

/-- The canonical coherent leading-image map is the map of the ORIGINAL two limit towers.
Its epimorphism is the specific image-lifting question; none is assumed here. -/
def productTotalWindowCoherentImageLift (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg p n)]
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] :
    limit (productTotalWindowHomologyFunctor M hneg p n) ⟶
      limit (productTotalWindowImageFunctor M hneg p n) :=
  limMap (productTotalWindowImageProjection M hneg p n)

/-- Every component of the coherent image map is the original finite-window image projection. -/
@[reassoc (attr := simp)]
theorem productTotalWindowCoherentImageLift_projection (p : ℕ) (n : ℤ)
    [HasLimit (productTotalWindowHomologyFunctor M hneg p n)]
    [HasLimit (productTotalWindowImageFunctor M hneg p n)] (r : OrderDual ℕ) :
    productTotalWindowCoherentImageLift M hneg p n ≫
        limit.π (productTotalWindowImageFunctor M hneg p n) r =
      limit.π (productTotalWindowHomologyFunctor M hneg p n) r ≫
        (productTotalWindowImageProjection M hneg p n).app r := by
  exact limMap_π _ _

end HomologicalComplex₂
