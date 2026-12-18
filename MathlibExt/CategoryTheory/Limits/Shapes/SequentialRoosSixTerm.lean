/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSnakeRowIsos
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The ORIGINAL inverse-limit / Roos-cokernel six-term exact sequence

Native Snake applied to the original product differences gives the connecting
map. The earned endpoint Isos retain the ACTUAL chosen limits and ORIGINAL
sequentialLimOne cokernels. Its native lift formula fixes the sign and original
quotient reader. Exact countable products are explicit; inverse-limit exactness
and any right-derived identification are not assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)

include hS

/-- The native Snake connecting map with the ACTUAL original limit/cokernel endpoints. -/
def sequentialRoosConnecting : limit S.X₃ ⟶ sequentialLimOne S.X₁ :=
  (sequentialRoosKernelRightIso S).inv ≫ (sequentialRoosSnakeInput S hS).δ ≫
    (sequentialRoosCokernelLeftIso S).hom

/-- The original kernel comparison preserves the actual native connecting map. -/
@[reassoc]
theorem sequentialRoosConnecting_kernel :
    (sequentialRoosKernelRightIso S).hom ≫ sequentialRoosConnecting S hS =
      (sequentialRoosSnakeInput S hS).δ ≫ (sequentialRoosCokernelLeftIso S).hom := by
  simp only [sequentialRoosConnecting, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

@[reassoc]
theorem sequentialLimitMap_g_connecting : limMap S.g ≫ sequentialRoosConnecting S hS = 0 := by
  let δ : (kernel (sequentialProductDifferenceMap S)).X₃ ⟶
      (cokernel (sequentialProductDifferenceMap S)).X₁ := (sequentialRoosSnakeInput S hS).δ
  have hk := (sequentialRoosKernelRowIso S).hom.comm₂₃
  change (sequentialRoosKernelMiddleIso S).hom ≫ limMap S.g =
    (kernel (sequentialProductDifferenceMap S)).g ≫ (sequentialRoosKernelRightIso S).hom at hk
  have hδ : (sequentialRoosKernelRightIso S).hom ≫ sequentialRoosConnecting S hS =
      δ ≫ (sequentialRoosCokernelLeftIso S).hom := sequentialRoosConnecting_kernel S hS
  have hz : (kernel (sequentialProductDifferenceMap S)).g ≫ δ = 0 := by
    change (sequentialRoosSnakeInput S hS).L₀.g ≫ (sequentialRoosSnakeInput S hS).δ = 0
    exact (sequentialRoosSnakeInput S hS).L₀_g_δ
  apply (cancel_epi (sequentialRoosKernelMiddleIso S).hom).1
  rw [← Category.assoc, hk, Category.assoc, hδ, ← Category.assoc, hz, zero_comp, comp_zero]

@[reassoc]
theorem sequentialRoosConnecting_limOneMap_f :
    sequentialRoosConnecting S hS ≫ sequentialLimOneMap S.f = 0 := by
  let δ : (kernel (sequentialProductDifferenceMap S)).X₃ ⟶
      (cokernel (sequentialProductDifferenceMap S)).X₁ := (sequentialRoosSnakeInput S hS).δ
  have hc := (sequentialRoosCokernelRowIso S).hom.comm₁₂
  change (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap S.f =
    (cokernel (sequentialProductDifferenceMap S)).f ≫
      (sequentialRoosCokernelMiddleIso S).hom at hc
  have hz : δ ≫ (cokernel (sequentialProductDifferenceMap S)).f = 0 := by
    change (sequentialRoosSnakeInput S hS).δ ≫ (sequentialRoosSnakeInput S hS).L₃.f = 0
    exact (sequentialRoosSnakeInput S hS).δ_L₃_f
  change ((sequentialRoosKernelRightIso S).inv ≫ δ ≫
    (sequentialRoosCokernelLeftIso S).hom) ≫ sequentialLimOneMap S.f = 0
  rw [Category.assoc, Category.assoc, hc]
  rw [← Category.assoc δ (cokernel (sequentialProductDifferenceMap S)).f
    (sequentialRoosCokernelMiddleIso S).hom, hz, zero_comp, comp_zero]

/-- The actual left-middle short complex uses the original inverse-limit map and connecting map. -/
def sequentialLimitConnectingShortComplex : ShortComplex C :=
  ShortComplex.mk (limMap S.g) (sequentialRoosConnecting S hS)
    (sequentialLimitMap_g_connecting S hS)

/-- The actual right-middle short complex uses the original connecting and Roos-cokernel maps. -/
def sequentialConnectingLimOneShortComplex : ShortComplex C :=
  ShortComplex.mk (sequentialRoosConnecting S hS) (sequentialLimOneMap S.f)
    (sequentialRoosConnecting_limOneMap_f S hS)

/-- The actual left-middle complex is the native Snake complex under the earned endpoints. -/
def sequentialLimitConnectingIso : (sequentialRoosSnakeInput S hS).L₁' ≅
    sequentialLimitConnectingShortComplex S hS :=
  ShortComplex.isoMk (sequentialRoosKernelMiddleIso S) (sequentialRoosKernelRightIso S)
    (sequentialRoosCokernelLeftIso S) (by
      have h := (sequentialRoosKernelRowIso S).hom.comm₂₃
      change (sequentialRoosKernelMiddleIso S).hom ≫ limMap S.g =
        (kernel (sequentialProductDifferenceMap S)).g ≫ (sequentialRoosKernelRightIso S).hom at h
      change (sequentialRoosKernelMiddleIso S).hom ≫ limMap S.g =
        (kernel (sequentialProductDifferenceMap S)).g ≫ (sequentialRoosKernelRightIso S).hom
      exact h)
    (sequentialRoosConnecting_kernel S hS)

/-- The actual right-middle complex is the native Snake complex under the earned endpoints. -/
def sequentialConnectingLimOneIso : (sequentialRoosSnakeInput S hS).L₂' ≅
    sequentialConnectingLimOneShortComplex S hS :=
  ShortComplex.isoMk (sequentialRoosKernelRightIso S) (sequentialRoosCokernelLeftIso S)
    (sequentialRoosCokernelMiddleIso S) (sequentialRoosConnecting_kernel S hS)
    (by
      have h := (sequentialRoosCokernelRowIso S).hom.comm₁₂
      change (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap S.f =
        (cokernel (sequentialProductDifferenceMap S)).f ≫
          (sequentialRoosCokernelMiddleIso S).hom at h
      change (sequentialRoosCokernelLeftIso S).hom ≫ sequentialLimOneMap S.f =
        (cokernel (sequentialProductDifferenceMap S)).f ≫ (sequentialRoosCokernelMiddleIso S).hom
      exact h)

theorem sequentialLimitRow_exact : (sequentialLimitRow S).Exact :=
  ShortComplex.exact_of_iso (sequentialRoosKernelRowIso S)
    (sequentialRoosSnakeInput S hS).L₀_exact

theorem sequentialLimitConnectingShortComplex_exact :
    (sequentialLimitConnectingShortComplex S hS).Exact :=
  ShortComplex.exact_of_iso (sequentialLimitConnectingIso S hS)
    (sequentialRoosSnakeInput S hS).L₁'_exact

theorem sequentialConnectingLimOneShortComplex_exact :
    (sequentialConnectingLimOneShortComplex S hS).Exact :=
  ShortComplex.exact_of_iso (sequentialConnectingLimOneIso S hS)
    (sequentialRoosSnakeInput S hS).L₂'_exact

theorem sequentialLimOneRow_exact : (sequentialLimOneRow S).Exact :=
  ShortComplex.exact_of_iso (sequentialRoosCokernelRowIso S)
    (sequentialRoosSnakeInput S hS).L₃_exact

/-- All five maps retain the ORIGINAL chosen-limit and original cokernel constructions. -/
abbrev sequentialLimitSixTerm : ComposableArrows C 5 :=
  mk₅ (limMap S.f) (limMap S.g) (sequentialRoosConnecting S hS)
    (sequentialLimOneMap S.f) (sequentialLimOneMap S.g)

/-- Native Snake proves exactness of the ACTUAL six-term sequence. -/
theorem sequentialLimitSixTerm_exact : (sequentialLimitSixTerm S hS).Exact :=
  exact_of_δ₀ (sequentialLimitRow_exact S hS).exact_toComposableArrows
    (exact_of_δ₀ (sequentialLimitConnectingShortComplex_exact S hS).exact_toComposableArrows
      (exact_of_δ₀ (sequentialConnectingLimOneShortComplex_exact S hS).exact_toComposableArrows
        (sequentialLimOneRow_exact S hS).exact_toComposableArrows))

/-- The original left limit map is mono; preservation of inverse-limit exactness is not used. -/
theorem sequentialLimitMap_f_mono : Mono (limMap S.f) := by
  haveI : Mono S.f := hS.mono_f
  change Mono ((lim (J := ℕᵒᵖ) (C := C)).map S.f)
  infer_instance

/-- The original right Roos-cokernel map is epi, by the actual product and quotient faces. -/
theorem sequentialLimOneMap_g_epi : Epi (sequentialLimOneMap S.g) := by
  haveI : Epi (sequentialProductMap S.g) := (sequentialProduct_shortExact S hS).epi_g
  haveI : Epi (sequentialLimOneπ S.X₂ ≫ sequentialLimOneMap S.g) := by
    rw [sequentialLimOneπ_comp_map]
    infer_instance
  exact epi_of_epi (sequentialLimOneπ S.X₂) (sequentialLimOneMap S.g)

/-- The NATIVE positive connecting specification retains the original product primitive/reader. -/
@[reassoc]
theorem sequentialRoosConnecting_eq {U : C}
    (x₃ : U ⟶ limit S.X₃) (x₂ : U ⟶ sequentialProduct S.X₂)
    (x₁ : U ⟶ sequentialProduct S.X₁)
    (h₂ : x₂ ≫ sequentialProductMap S.g = x₃ ≫ sequentialLimitToProduct S.X₃)
    (h₁ : x₁ ≫ sequentialProductMap S.f = x₂ ≫ sequentialDifference S.X₂) :
    x₃ ≫ sequentialRoosConnecting S hS = x₁ ≫ sequentialLimOneπ S.X₁ := by
  have h₂' : x₂ ≫ (sequentialRoosSnakeInput S hS).L₁.g =
      (x₃ ≫ (sequentialRoosKernelRightIso S).inv) ≫
        (sequentialRoosSnakeInput S hS).v₀₁.τ₃ := by
    change x₂ ≫ sequentialProductMap S.g =
      (x₃ ≫ (sequentialRoosKernelRightIso S).inv) ≫
        (kernel.ι (sequentialProductDifferenceMap S)).τ₃
    rw [Category.assoc, sequentialRoosKernelRightIso_inv_ι]
    exact h₂
  have hδ := (sequentialRoosSnakeInput S hS).δ_eq
    (x₃ ≫ (sequentialRoosKernelRightIso S).inv) x₂ x₁ h₂' h₁
  let δ : (kernel (sequentialProductDifferenceMap S)).X₃ ⟶
      (cokernel (sequentialProductDifferenceMap S)).X₁ := (sequentialRoosSnakeInput S hS).δ
  have h := congrArg (fun f => f ≫ (sequentialRoosCokernelLeftIso S).hom) hδ
  change ((x₃ ≫ (sequentialRoosKernelRightIso S).inv) ≫ δ) ≫
      (sequentialRoosCokernelLeftIso S).hom =
    (x₁ ≫ (cokernel.π (sequentialProductDifferenceMap S)).τ₁) ≫
      (sequentialRoosCokernelLeftIso S).hom at h
  change x₃ ≫ ((sequentialRoosKernelRightIso S).inv ≫ δ ≫
    (sequentialRoosCokernelLeftIso S).hom) = x₁ ≫ sequentialLimOneπ S.X₁
  calc
    _ = ((x₃ ≫ (sequentialRoosKernelRightIso S).inv) ≫ δ) ≫
        (sequentialRoosCokernelLeftIso S).hom := by simp only [Category.assoc]
    _ = (x₁ ≫ (cokernel.π (sequentialProductDifferenceMap S)).τ₁) ≫
        (sequentialRoosCokernelLeftIso S).hom := h
    _ = x₁ ≫ ((cokernel.π (sequentialProductDifferenceMap S)).τ₁ ≫
        (sequentialRoosCokernelLeftIso S).hom) := Category.assoc _ _ _
    _ = _ := congrArg (fun f => x₁ ≫ f) (sequentialRoosCokernelLeftIso_π S)

end CategoryTheory.Limits
