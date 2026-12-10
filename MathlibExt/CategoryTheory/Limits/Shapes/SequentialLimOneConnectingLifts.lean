/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneExact

/-!
# The actual sequential Snake connecting map on lifted morphisms

A morphism into the final chosen limit can be lifted to the middle
product. If its actual difference lifts to the first product, the
canonical sequential connecting map is the first product's original
cokernel class. This follows from the native Snake formula and the
native kernel/cokernel projection charts, with independent universes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- Actual product lifts compute the canonical connecting map, retaining
the native Snake map and both original projection formulas. -/
theorem sequentialLimOneConnectingOfProductEpi_comp_eq_of_lifts
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (hPg : Epi (sequentialProductMap S.g)) [HasLimit S.X₃]
    {X : C} (ξ : X ⟶ limit S.X₃) (b : X ⟶ sequentialProduct S.X₂)
    (a : X ⟶ sequentialProduct S.X₁)
    (hb : b ≫ sequentialProductMap S.g = ξ ≫ sequentialLimitToProduct S.X₃)
    (ha : a ≫ sequentialProductMap S.f = b ≫ sequentialDifference S.X₂) :
    ξ ≫ sequentialLimOneConnectingOfProductEpi S hS hPg =
      a ≫ sequentialLimOneπ S.X₁ := by
  let P := sequentialProductShortComplex S
  let d : P ⟶ P :=
    { τ₁ := sequentialDifference S.X₁
      τ₂ := sequentialDifference S.X₂
      τ₃ := sequentialDifference S.X₃
      comm₁₂ := (sequentialDifference_naturality S.f).symm
      comm₂₃ := (sequentialDifference_naturality S.g).symm }
  let hP := sequentialProductShortComplex_shortExact_of_epi S hS hPg
  let I : ShortComplex.SnakeInput C :=
    { L₀ := kernel d
      L₁ := P
      L₂ := P
      L₃ := cokernel d
      v₀₁ := kernel.ι d
      v₁₂ := d
      v₂₃ := cokernel.π d
      h₀ := kernelIsKernel d
      h₃ := cokernelIsCokernel d
      L₁_exact := hP.exact
      epi_L₁_g := hP.epi_g
      L₂_exact := hP.exact
      mono_L₂_f := hP.mono_f }
  let k₃ : I.L₀.X₃ ≅ kernel (sequentialDifference S.X₃) := by
    change ShortComplex.π₃.obj (kernel d) ≅ kernel (ShortComplex.π₃.map d)
    exact PreservesKernel.iso ShortComplex.π₃ d
  let l₃ : limit S.X₃ ≅ I.L₀.X₃ := sequentialLimitKernelIso S.X₃ ≪≫ k₃.symm
  let c₁ : I.L₃.X₁ ≅ sequentialLimOne S.X₁ := by
    change ShortComplex.π₁.obj (cokernel d) ≅ cokernel (ShortComplex.π₁.map d)
    exact PreservesCokernel.iso ShortComplex.π₁ d
  have hk : k₃.inv ≫ I.v₀₁.τ₃ = kernel.ι (sequentialDifference S.X₃) := by
    change (PreservesKernel.iso ShortComplex.π₃ d).inv ≫
      ShortComplex.π₃.map (kernel.ι d) = kernel.ι (ShortComplex.π₃.map d)
    exact PreservesKernel.iso_inv_ι ShortComplex.π₃ d
  have hl : l₃.hom ≫ I.v₀₁.τ₃ = sequentialLimitToProduct S.X₃ := by
    change ((sequentialLimitKernelIso S.X₃).hom ≫ k₃.inv) ≫ I.v₀₁.τ₃ = _
    rw [Category.assoc, hk]
    exact sequentialLimitKernelIso_hom_ι S.X₃
  have hc : I.v₂₃.τ₁ ≫ c₁.hom = sequentialLimOneπ S.X₁ := by
    change ShortComplex.π₁.map (cokernel.π d) ≫
      (PreservesCokernel.iso ShortComplex.π₁ d).hom = cokernel.π (ShortComplex.π₁.map d)
    exact PreservesCokernel.π_iso_hom ShortComplex.π₁ d
  have hδ := I.δ_eq (ξ ≫ l₃.hom) b a
    (by
      change b ≫ sequentialProductMap S.g = (ξ ≫ l₃.hom) ≫ I.v₀₁.τ₃
      rw [Category.assoc, hl]
      exact hb)
    ha
  have h := congrArg (fun f => f ≫ c₁.hom) hδ
  change ξ ≫ (l₃.hom ≫ I.δ ≫ c₁.hom) = a ≫ sequentialLimOneπ S.X₁
  simpa only [Category.assoc, hc] using h

end CategoryTheory.Limits
