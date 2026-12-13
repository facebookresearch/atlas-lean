/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.BoundarySnakeFiveTerm
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Exact coefficient transport for finite boundary quotients and snake maps

An additive functor preserving finite limits and finite colimits transports
kernel quotients through the canonical kernel and cokernel comparisons.
The quotient comparison is natural in commuting squares of the original
morphisms. These are the native abelian coimage maps.

The same functor carries the canonical snake connecting morphism to the
connecting morphism of the mapped short exact diagram. Its formula follows
from the original pullback representative and the kernel/cokernel charts.
Applied to a fixed positive spectral-sequence stage, it compares the
connecting maps of its finite boundary sequence and its coefficient image.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂ w

namespace CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The coefficient image of a kernel quotient is the kernel quotient of the mapped morphism. -/
def exactKernelQuotientIso {X Y : C} (p : X ⟶ Y) :
    F.obj (cokernel (kernel.ι p)) ≅ cokernel (kernel.ι (F.map p)) :=
  PreservesCokernel.iso F (kernel.ι p) ≪≫
    asIso (cokernel.map (F.map (kernel.ι p)) (kernel.ι (F.map p))
      (PreservesKernel.iso F p).hom (𝟙 _) (by
        rw [Category.comp_id, PreservesKernel.iso_hom, kernelComparison_comp_ι]))

@[reassoc]
theorem exactKernelQuotientIso_π_hom {X Y : C} (p : X ⟶ Y) :
    F.map (cokernel.π (kernel.ι p)) ≫ (exactKernelQuotientIso F p).hom =
      cokernel.π (kernel.ι (F.map p)) := by
  change F.map (cokernel.π (kernel.ι p)) ≫ (PreservesCokernel.iso F (kernel.ι p)).hom ≫
    cokernel.map (F.map (kernel.ι p)) (kernel.ι (F.map p))
      (PreservesKernel.iso F p).hom (𝟙 _) (by
        rw [Category.comp_id, PreservesKernel.iso_hom, kernelComparison_comp_ι]) =
      cokernel.π (kernel.ι (F.map p))
  simp only [PreservesCokernel.π_iso_hom_assoc, cokernel.map,
    cokernel.π_desc, Category.id_comp]

@[reassoc]
theorem exactKernelQuotientIso_π_inv {X Y : C} (p : X ⟶ Y) :
    cokernel.π (kernel.ι (F.map p)) ≫ (exactKernelQuotientIso F p).inv =
      F.map (cokernel.π (kernel.ι p)) := by
  apply (cancel_mono (exactKernelQuotientIso F p).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    exactKernelQuotientIso_π_hom F p]

/-- Kernel-quotient coefficient charts are natural in the native abelian coimage map. -/
@[reassoc]
theorem exactKernelQuotientIso_naturality {X Y X' Y' : C}
    (p : X ⟶ Y) (p' : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (w : p ≫ b = a ≫ p') :
    F.map (Abelian.coim.map (Arrow.homMk a b w.symm)) ≫
        (exactKernelQuotientIso F p').hom =
      (exactKernelQuotientIso F p).hom ≫
        Abelian.coim.map (Arrow.homMk (F.map a) (F.map b)
          (by rw [← F.map_comp, ← F.map_comp, w])) := by
  let m := Abelian.coim.map (Arrow.homMk a b w.symm)
  let n := Abelian.coim.map (Arrow.homMk (F.map a) (F.map b)
    (by rw [← F.map_comp, ← F.map_comp, w]))
  have hm : cokernel.π (kernel.ι p) ≫ m = a ≫ cokernel.π (kernel.ι p') := by
    simp only [m, Abelian.coim, Arrow.homMk, Abelian.coimage.π, cokernel.π_desc]
  have hn : cokernel.π (kernel.ι (F.map p)) ≫ n =
      F.map a ≫ cokernel.π (kernel.ι (F.map p')) := by
    simp only [n, Abelian.coim, Arrow.homMk, Abelian.coimage.π, cokernel.π_desc]
  apply (cancel_epi (F.map (cokernel.π (kernel.ι p)))).1
  calc
    F.map (cokernel.π (kernel.ι p)) ≫ F.map m ≫ (exactKernelQuotientIso F p').hom =
        F.map (cokernel.π (kernel.ι p) ≫ m) ≫ (exactKernelQuotientIso F p').hom := by
      rw [← Category.assoc, ← F.map_comp]
    _ = F.map a ≫ F.map (cokernel.π (kernel.ι p')) ≫
        (exactKernelQuotientIso F p').hom := by rw [hm, F.map_comp, Category.assoc]
    _ = F.map a ≫ cokernel.π (kernel.ι (F.map p')) := by
      rw [exactKernelQuotientIso_π_hom]
    _ = cokernel.π (kernel.ι (F.map p)) ≫ n := hn.symm
    _ = F.map (cokernel.π (kernel.ι p)) ≫ (exactKernelQuotientIso F p).hom ≫ n := by
      rw [← Category.assoc, exactKernelQuotientIso_π_hom]

end CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R₁ R₂ : ShortComplex C}

/-- An exact coefficient functor carries the connecting map through its kernel/cokernel charts. -/
@[reassoc]
theorem canonicalSnakeConnecting_map_forward (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    F.map (canonicalSnakeConnecting φ h₁ h₂) ≫ (PreservesCokernel.iso F φ.τ₁).hom =
      (PreservesKernel.iso F φ.τ₃).hom ≫
        canonicalSnakeConnecting (F.mapShortComplex.map φ)
          (h₁.map_of_exact F) (h₂.map_of_exact F) := by
  let I := canonicalSnakeInput φ h₁ h₂
  let e := canonicalSnakeKernelThirdIso φ h₁ h₂
  let π : I.P ⟶ kernel φ.τ₃ := pullback.snd _ _ ≫ e.hom
  let y₂ : I.P ⟶ R₁.X₂ := pullback.fst _ _
  let y₁ : I.P ⟶ R₂.X₁ := I.φ₁
  have h₂' : y₂ ≫ R₁.g = π ≫ kernel.ι φ.τ₃ := by
    calc
      y₂ ≫ R₁.g = pullback.snd _ _ ≫ I.v₀₁.τ₃ := pullback.condition _ _
      _ = π ≫ kernel.ι φ.τ₃ := by
        dsimp only [π, e]
        rw [Category.assoc, canonicalSnakeKernelThirdIso_hom_ι]
  have h₁' : y₁ ≫ R₂.f = y₂ ≫ φ.τ₂ := by
    simpa only [y₁, y₂, SnakeInput.φ₂] using I.φ₁_L₂_f
  have hδ := canonicalSnakeConnecting_eq φ h₁ h₂ π y₂ y₁ h₂' h₁'
  letI : Epi R₁.g := h₁.epi_g
  haveI : Epi π := by dsimp only [π]; infer_instance
  have h₂F : F.map y₂ ≫ F.map R₁.g =
      (F.map π ≫ (PreservesKernel.iso F φ.τ₃).hom) ≫ kernel.ι (F.map φ.τ₃) := by
    rw [Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι,
      ← F.map_comp, ← F.map_comp, h₂']
  have h₁F : F.map y₁ ≫ F.map R₂.f = F.map y₂ ≫ F.map φ.τ₂ := by
    rw [← F.map_comp, ← F.map_comp, h₁']
  have hδF := canonicalSnakeConnecting_eq (F.mapShortComplex.map φ)
    (h₁.map_of_exact F) (h₂.map_of_exact F)
    (F.map π ≫ (PreservesKernel.iso F φ.τ₃).hom) (F.map y₂) (F.map y₁) h₂F h₁F
  apply (cancel_epi (F.map π)).1
  calc
    F.map π ≫ F.map (canonicalSnakeConnecting φ h₁ h₂) ≫
        (PreservesCokernel.iso F φ.τ₁).hom =
      F.map (π ≫ canonicalSnakeConnecting φ h₁ h₂) ≫
        (PreservesCokernel.iso F φ.τ₁).hom := by rw [← Category.assoc, ← F.map_comp]
    _ = F.map (y₁ ≫ cokernel.π φ.τ₁) ≫ (PreservesCokernel.iso F φ.τ₁).hom := by rw [hδ]
    _ = F.map y₁ ≫ cokernel.π (F.map φ.τ₁) := by
      rw [F.map_comp, Category.assoc, PreservesCokernel.π_iso_hom]
    _ = F.map π ≫ (PreservesKernel.iso F φ.τ₃).hom ≫
        canonicalSnakeConnecting (F.mapShortComplex.map φ)
          (h₁.map_of_exact F) (h₂.map_of_exact F) := by
      simpa only [Category.assoc] using hδF.symm

/-- The inverse cokernel chart gives the literal coefficient image of the connecting morphism. -/
theorem canonicalSnakeConnecting_map (φ : R₁ ⟶ R₂)
    (h₁ : R₁.ShortExact) (h₂ : R₂.ShortExact) :
    F.map (canonicalSnakeConnecting φ h₁ h₂) =
      (PreservesKernel.iso F φ.τ₃).hom ≫
        canonicalSnakeConnecting (F.mapShortComplex.map φ)
          (h₁.map_of_exact F) (h₂.map_of_exact F) ≫ (PreservesCokernel.iso F φ.τ₁).inv := by
  apply (cancel_mono (PreservesCokernel.iso F φ.τ₁).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    canonicalSnakeConnecting_map_forward F φ h₁ h₂]

end CategoryTheory.ShortComplex

namespace CategoryTheory.SpectralSequence

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ} {S T : SpectralSequence C c r₀}

/-- The connecting map belongs to the coefficient image of the finite boundary sequence. -/
def positiveBoundaryMappedConnecting (φ : S ⟶ T) (i : κ) (k : ℕ) :
    kernel (F.map (positiveStageKernelQuotientMap φ i k)) ⟶
      cokernel (F.map (positiveStageBoundaryKernelMap φ i k)) :=
  ShortComplex.canonicalSnakeConnecting
    (F.mapShortComplex.map (positiveBoundaryQuotientSequenceMap φ i k))
    ((positiveBoundaryQuotientSequence_shortExact S i k).map_of_exact F)
    ((positiveBoundaryQuotientSequence_shortExact T i k).map_of_exact F)

/-- Finite boundary connecting maps commute with exact coefficient transport. -/
@[reassoc]
theorem positiveBoundaryConnecting_map_forward (φ : S ⟶ T) (i : κ) (k : ℕ) :
    F.map (positiveBoundaryConnecting φ i k) ≫
        (PreservesCokernel.iso F (positiveStageBoundaryKernelMap φ i k)).hom =
      (PreservesKernel.iso F (positiveStageKernelQuotientMap φ i k)).hom ≫
        positiveBoundaryMappedConnecting F φ i k :=
  ShortComplex.canonicalSnakeConnecting_map_forward F _
    (positiveBoundaryQuotientSequence_shortExact S i k)
    (positiveBoundaryQuotientSequence_shortExact T i k)

/-- The original finite connecting morphism is recovered through both coefficient charts. -/
theorem positiveBoundaryConnecting_map (φ : S ⟶ T) (i : κ) (k : ℕ) :
    F.map (positiveBoundaryConnecting φ i k) =
      (PreservesKernel.iso F (positiveStageKernelQuotientMap φ i k)).hom ≫
        positiveBoundaryMappedConnecting F φ i k ≫
          (PreservesCokernel.iso F (positiveStageBoundaryKernelMap φ i k)).inv :=
  ShortComplex.canonicalSnakeConnecting_map F _
    (positiveBoundaryQuotientSequence_shortExact S i k)
    (positiveBoundaryQuotientSequence_shortExact T i k)

end CategoryTheory.SpectralSequence
