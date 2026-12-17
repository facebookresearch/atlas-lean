/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ZeroDifferentialHomologyEndpoints

/-!
# Naturality of kernel and cokernel homology endpoints

When one differential vanishes, the existing homology endpoint chart
commutes with every morphism of short complexes. The resulting square
uses the original kernel inclusion or cokernel projection. No chosen
homology representatives or additional exactness data are needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T : ShortComplex C}

/-- **Naturality of the zero-incoming kernel chart.** If both incoming
differentials vanish, a short-complex morphism induces the original
kernel map under \(H(S)\cong\ker(S.g)\).

Source: derived here. -/
@[reassoc]
theorem homologyKernelIsoOfLeftZero_naturality
    (φ : S ⟶ T) (hS : S.f = 0) (hT : T.f = 0) :
    homologyMap φ ≫ (T.homologyKernelIsoOfLeftZero hT).hom =
      (S.homologyKernelIsoOfLeftZero hS).hom ≫
        kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm := by
  apply (cancel_mono (kernel.ι T.g)).mp
  apply (cancel_epi S.homologyπ).mp
  calc
    _ = (S.homologyπ ≫ homologyMap φ) ≫
        (T.homologyKernelIsoOfLeftZero hT).hom ≫ kernel.ι T.g := by
      simp only [Category.assoc]
    _ = (cyclesMap φ ≫ T.homologyπ) ≫
        (T.homologyKernelIsoOfLeftZero hT).hom ≫ kernel.ι T.g := by
      rw [homologyπ_naturality]
    _ = cyclesMap φ ≫ T.iCycles := by
      simpa only [Category.assoc] using
        congrArg (fun f => cyclesMap φ ≫ f) (T.homologyKernelIsoOfLeftZero_π hT)
    _ = S.iCycles ≫ φ.τ₂ := cyclesMap_i φ
    _ = (S.homologyπ ≫ (S.homologyKernelIsoOfLeftZero hS).hom ≫
        kernel.ι S.g) ≫ φ.τ₂ := by rw [homologyKernelIsoOfLeftZero_π]
    _ = _ := by simp only [Category.assoc, kernel.map, kernel.lift_ι]

/-- **Inverse kernel endpoint square.** The inverse chart carries the
same induced kernel map back to the native homology map.

Source: derived here. -/
@[reassoc]
theorem homologyKernelIsoOfLeftZero_inv_naturality
    (φ : S ⟶ T) (hS : S.f = 0) (hT : T.f = 0) :
    kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm ≫
        (T.homologyKernelIsoOfLeftZero hT).inv =
      (S.homologyKernelIsoOfLeftZero hS).inv ≫ homologyMap φ := by
  have h := homologyKernelIsoOfLeftZero_naturality φ hS hT
  have ht := congrArg
    (fun f => (S.homologyKernelIsoOfLeftZero hS).inv ≫ f ≫
      (T.homologyKernelIsoOfLeftZero hT).inv) h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using ht.symm

/-- **Naturality of the inverse zero-outgoing cokernel chart.** If
both outgoing differentials vanish, the original cokernel map agrees
with the homology map after the inverse endpoint charts.

Source: derived here. -/
@[reassoc]
theorem homologyCokernelIsoOfRightZero_inv_naturality
    (φ : S ⟶ T) (hS : S.g = 0) (hT : T.g = 0) :
    cokernel.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm ≫
        (T.homologyCokernelIsoOfRightZero hT).inv =
      (S.homologyCokernelIsoOfRightZero hS).inv ≫ homologyMap φ := by
  apply (cancel_epi (cokernel.π S.f)).mp
  apply (cancel_mono T.homologyι).mp
  calc
    _ = φ.τ₂ ≫ T.pOpcycles := by
      simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
        homologyCokernelIsoOfRightZero_ι]
    _ = S.pOpcycles ≫ opcyclesMap φ := (p_opcyclesMap φ).symm
    _ = (cokernel.π S.f ≫ (S.homologyCokernelIsoOfRightZero hS).inv ≫
        S.homologyι) ≫ opcyclesMap φ := by
      rw [homologyCokernelIsoOfRightZero_ι]
    _ = cokernel.π S.f ≫ (S.homologyCokernelIsoOfRightZero hS).inv ≫
        (homologyMap φ ≫ T.homologyι) := by
      simp only [Category.assoc, homologyι_naturality]
    _ = _ := by simp only [Category.assoc]

/-- **Cokernel endpoint square.** The forward chart identifies the
native homology map with the induced map of the original cokernels.

Source: derived here. -/
@[reassoc]
theorem homologyCokernelIsoOfRightZero_naturality
    (φ : S ⟶ T) (hS : S.g = 0) (hT : T.g = 0) :
    homologyMap φ ≫ (T.homologyCokernelIsoOfRightZero hT).hom =
      (S.homologyCokernelIsoOfRightZero hS).hom ≫
        cokernel.map S.f T.f φ.τ₁ φ.τ₂ φ.comm₁₂.symm := by
  have h := homologyCokernelIsoOfRightZero_inv_naturality φ hS hT
  have ht := congrArg
    (fun f => (S.homologyCokernelIsoOfRightZero hS).hom ≫ f ≫
      (T.homologyCokernelIsoOfRightZero hT).hom) h
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using ht.symm

end CategoryTheory.ShortComplex
