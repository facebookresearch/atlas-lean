/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryCoordinates

/-!
# Actual power-step naturality of the native graded-layer boundary

One more original operator application gives an actual map between the
kernel-layer range short exact sequences. It is zero on the left graded
kernel layer and is the original range advance on the two range objects.
Integer-scalar endomorphisms commute with these actual sequence maps.

Native kernel and cokernel maps therefore give a genuine morphism of snake
inputs. The native connecting maps, and their concrete module coordinates,
satisfy the corresponding actual naturality equation.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The original graded-layer sequences have an actual next-power map.**
Its components are zero on \(K_{n+1}/K_n\), the original advance
\(I_n\to I_{n+1}\), and the original advance \(I_{n+1}\to I_{n+2}\).

**Context.** The zero left component follows from the actual layer
sequence composite. Both range maps retain their original Hom witnesses.

Source: derived here. -/
def layerPowerStep (X : E) (e : End Y) (n : ℕ) :
    kernelLayerRangeSequence X e n ⟶ kernelLayerRangeSequence X e (n + 1) where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom (advancePowerRange X e n)
  τ₃ := ModuleCat.ofHom (advancePowerRange X e (n + 1))
  comm₁₂ := by
    rw [zero_comp]
    exact (kernelLayerRangeSequence X e n).zero.symm
  comm₂₃ := rfl

/-- **The actual integer-scalar sequence endomorphisms commute with the power step.**
The equation is \(\psi_n\gg t_n=t_n\gg\psi_{n+1}\) for
\(\psi_n=z\,1_{S_n}\).

**Context.** This is native integer-scalar bilinearity in the actual
preadditive short-complex category, with no expected naturality premise.

Source: derived here. -/
theorem layerPowerStep_scalar_commutes (e : End Y) (n : ℕ) (z : ℤ) :
    layerScalarEndomorphism X e n z ≫ layerPowerStep X e n =
      layerPowerStep X e n ≫ layerScalarEndomorphism X e (n + 1) z := by
  change (z • 𝟙 _) ≫ layerPowerStep X e n = layerPowerStep X e n ≫ (z • 𝟙 _)
  rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, Category.comp_id]

/-- **The original power step induces an actual native snake-input morphism.**
The outer maps are the native kernel and cokernel maps of the actual
scalar-commuting square, and the two middle maps are the original sequence step.

**Context.** Actual native universal kernel/cokernel maps supply the
two outer squares. No connecting-map or quotient-comparison outcome is assumed.

Source: derived here. -/
def snakePowerStep (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    layerScalarSnake X e n z ⟶ layerScalarSnake X e (n + 1) z where
  f₀ := kernel.map (layerScalarEndomorphism X e n z)
    (layerScalarEndomorphism X e (n + 1) z) (layerPowerStep X e n) (layerPowerStep X e n)
    (layerPowerStep_scalar_commutes (X := X) e n z)
  f₁ := layerPowerStep X e n
  f₂ := layerPowerStep X e n
  f₃ := cokernel.map (layerScalarEndomorphism X e n z)
    (layerScalarEndomorphism X e (n + 1) z) (layerPowerStep X e n) (layerPowerStep X e n)
    (layerPowerStep_scalar_commutes (X := X) e n z)
  comm₀₁ := by
    change kernel.map _ _ _ _ _ ≫ kernel.ι _ = kernel.ι _ ≫ _
    simp
  comm₁₂ := (layerPowerStep_scalar_commutes (X := X) e n z).symm
  comm₂₃ := by
    change _ ≫ cokernel.π _ = cokernel.π _ ≫ cokernel.map _ _ _ _ _
    simp

/-- **The actual native connecting maps satisfy power-step naturality.**
The equation is \(\delta_n\gg(t_n^{\operatorname{coker}})_1=
(t_n^{\operatorname{ker}})_3\gg\delta_{n+1}\).

**Context.** The native snake naturality theorem applies to the
actual constructed four-row morphism; no boundary comparison is a premise.

Source: derived here. -/
theorem nativeConnecting_powerStep_naturality (e : End Y) (n : ℕ) (z : ℤ) :
    nativeConnecting X e n z ≫ (snakePowerStep X e n z).f₃.τ₁ =
      (snakePowerStep X e n z).f₀.τ₃ ≫ nativeConnecting X e (n + 1) z :=
  ShortComplex.SnakeInput.naturality_δ (snakePowerStep X e n z)

/-- **The actual right-kernel coordinate transport.**
The map uses the original native kernel step and the actual two right
module-kernel charts, in their original inverse-step-forward order.

Source: derived here. -/
def rightKernelCoordinateStep (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    ModuleCat.of ℤ (layerScalarEndomorphism X e n z).τ₃.hom.ker ⟶
      ModuleCat.of ℤ (layerScalarEndomorphism X e (n + 1) z).τ₃.hom.ker :=
  ((rightKernelChart X e n z).inv ≫ (snakePowerStep X e n z).f₀.τ₃) ≫
    (rightKernelChart X e (n + 1) z).hom

/-- **The actual left-cokernel coordinate transport.**
The map retains the original native cokernel step and its two actual
module range-quotient charts.

Source: derived here. -/
def leftCokernelCoordinateStep (X : E) (e : End Y) (n : ℕ) (z : ℤ) :
    ModuleCat.of ℤ ((kernelLayerRangeSequence X e n).X₁ ⧸
      (layerScalarEndomorphism X e n z).τ₁.hom.range) ⟶
    ModuleCat.of ℤ ((kernelLayerRangeSequence X e (n + 1)).X₁ ⧸
      (layerScalarEndomorphism X e (n + 1) z).τ₁.hom.range) :=
  ((leftCokernelChart X e n z).inv ≫ (snakePowerStep X e n z).f₃.τ₁) ≫
    (leftCokernelChart X e (n + 1) z).hom

/-- **The original coordinate boundary satisfies actual power-step naturality.**
One has \(\partial_n\gg c_n=k_n\gg\partial_{n+1}\) with the
actual right-kernel and left-quotient coordinate transports.

**Context.** The native boundary naturality equation is conjugated
only by the actual module kernel/cokernel charts, not an expected comparison.

Source: derived here. -/
theorem connectingCoordinates_powerStep_naturality (e : End Y) (n : ℕ) (z : ℤ) :
    connectingCoordinates X e n z ≫ leftCokernelCoordinateStep X e n z =
      rightKernelCoordinateStep X e n z ≫ connectingCoordinates X e (n + 1) z := by
  simp only [connectingCoordinates, leftCokernelCoordinateStep, rightKernelCoordinateStep,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [nativeConnecting_powerStep_naturality]

end MathlibExt.EndHomLayerBockstein
