/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.KernelGradedCoefficientChange

/-!
# Functors of restriction-kernel pieces and grades

At a fixed degree and cut, the restriction-kernel pieces form a functor of
spectral objects. At two ordered cuts, their quotient forms another functor.
The kernel and cokernel maps define the identity and composition laws.

Exact coefficient change gives natural isomorphisms between these functors,
with the inclusion and quotient characteristics of the coefficient comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uD vD uI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {ι : Type uI} [Preorder ι] [OrderBot ι] [OrderTop ι]

/-- Let C be abelian and ι a bounded preorder. Fix an integer degree n and a cut i. The identity
spectral morphism induces the identity restriction-kernel map. -/
@[simp]
theorem Hom.stableIntervalKernelMap_id (Y : SpectralObject C ι) (n : ℤ) (i : ι) :
    (𝟙 Y).stableIntervalKernelMap n i = 𝟙 _ := by
  apply (cancel_mono (Y.stableIntervalKernelFiltration n i).arrow).1
  simp only [Hom.stableIntervalKernelMap_arrow, SpectralObject.id_hom,
    NatTrans.id_app, Category.comp_id, Category.id_comp]

/-- Let C be abelian and ι a bounded preorder. Fix an integer degree n and a cut i. Restriction-kernel
maps compose in the order of the spectral morphisms. -/
@[reassoc]
theorem Hom.stableIntervalKernelMap_comp {Y Z T : SpectralObject C ι}
    (φ : Y ⟶ Z) (ψ : Z ⟶ T) (n : ℤ) (i : ι) :
    (φ ≫ ψ).stableIntervalKernelMap n i =
      φ.stableIntervalKernelMap n i ≫ ψ.stableIntervalKernelMap n i := by
  apply (cancel_mono (T.stableIntervalKernelFiltration n i).arrow).1
  simp only [Category.assoc, Hom.stableIntervalKernelMap_arrow,
    Hom.stableIntervalKernelMap_arrow_assoc, SpectralObject.comp_hom, NatTrans.comp_app]

/-- Let C be abelian and ι a bounded preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. The
identity spectral morphism induces the identity grade map. -/
@[simp]
theorem Hom.stableIntervalKernelGradedMap_id
    (Y : SpectralObject C ι) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    (𝟙 Y).stableIntervalKernelGradedMap n h = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (Y.stableIntervalKernelFiltration_monotone n h)))).1
  simp only [Hom.stableIntervalKernelGradedMap_π, Hom.stableIntervalKernelMap_id,
    Category.id_comp, Category.comp_id]

/-- Let C be abelian and ι a bounded preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂. Grade
maps compose through their quotient projections. -/
@[reassoc]
theorem Hom.stableIntervalKernelGradedMap_comp {Y Z T : SpectralObject C ι}
    (φ : Y ⟶ Z) (ψ : Z ⟶ T) (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    (φ ≫ ψ).stableIntervalKernelGradedMap n h =
      φ.stableIntervalKernelGradedMap n h ≫ ψ.stableIntervalKernelGradedMap n h := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (Y.stableIntervalKernelFiltration_monotone n h)))).1
  simp only [Category.assoc, Hom.stableIntervalKernelGradedMap_π,
    Hom.stableIntervalKernelGradedMap_π_assoc, Hom.stableIntervalKernelMap_comp]

/-- Let C be abelian and ι a bounded preorder. Fix an integer degree n and a cut i. Restriction-kernel
pieces at a fixed degree and cut. -/
def kernelFiltrationFunctor (C : Type uC) [Category.{vC} C] [Abelian C]
    (ι : Type uI) [Preorder ι] [OrderBot ι] [OrderTop ι] (n : ℤ) (i : ι) :
    SpectralObject C ι ⥤ C where
  obj Y := (Y.stableIntervalKernelFiltration n i : C)
  map φ := φ.stableIntervalKernelMap n i
  map_id Y := Hom.stableIntervalKernelMap_id Y n i
  map_comp φ ψ := Hom.stableIntervalKernelMap_comp φ ψ n i

/-- Let C be abelian and ι a bounded preorder. Fix an integer degree n and ordered cuts i₁ ≤ i₂.
Quotients between two ordered restriction-kernel pieces. -/
def kernelGradedFunctor (C : Type uC) [Category.{vC} C] [Abelian C]
    (ι : Type uI) [Preorder ι] [OrderBot ι] [OrderTop ι]
    (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) : SpectralObject C ι ⥤ C where
  obj Y := Y.stableIntervalKernelGraded n h
  map φ := φ.stableIntervalKernelGradedMap n h
  map_id Y := Hom.stableIntervalKernelGradedMap_id Y n h
  map_comp φ ψ := Hom.stableIntervalKernelGradedMap_comp φ ψ n h

end CategoryTheory.Abelian.SpectralObject

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {ι : Type uI} [Preorder ι] [OrderBot ι] [OrderTop ι]

/-- For additive exact F : C → D of abelian categories, the functor Y ↦ F(ker r_i(Y)) is naturally
isomorphic to Y ↦ ker r_i(FY), for integer n and cut i in a bounded preorder. Here r_i is
restriction from H^n(⊥ → ⊤) to H^n(i → ⊤); components are the canonical preserved-kernel
comparisons. -/
def mapSpectralObjectKernelFiltrationNatIso (n : ℤ) (i : ι) :
    Abelian.SpectralObject.kernelFiltrationFunctor C ι n i ⋙ F ≅
      F.spectralObjectFunctor ⋙ Abelian.SpectralObject.kernelFiltrationFunctor D ι n i :=
  NatIso.ofComponents (fun Y => F.mapSpectralObjectKernelFiltrationIso Y n i)
    (fun φ => F.mapSpectralObjectKernelFiltrationIso_naturality φ n i)

/-- For additive exact F : C → D of abelian categories, the functor Y ↦ F(ker r_i₂/ker r_i₁) is
naturally isomorphic to the grade functor of FY at the same integer degree n and ordered cuts i₁ ≤
i₂ in a bounded preorder. Here r_i is degree-n restriction to i → ⊤; components are the canonical
preserved-cokernel comparisons. -/
def mapSpectralObjectKernelGradedNatIso (n : ℤ) {i₁ i₂ : ι} (h : i₁ ≤ i₂) :
    Abelian.SpectralObject.kernelGradedFunctor C ι n h ⋙ F ≅
      F.spectralObjectFunctor ⋙ Abelian.SpectralObject.kernelGradedFunctor D ι n h :=
  NatIso.ofComponents (fun Y => F.mapSpectralObjectKernelGradedIso Y n h)
    (fun φ => F.mapSpectralObjectKernelGradedIso_naturality φ n h)

end CategoryTheory.Functor
