/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryNaturality

/-!
# Actual scalar-multiple naturality of native layer boundaries

Multiplying the scalar z by an integer t gives a genuine diagram from the
z-endomorphism of the original exact layer row to its tz-endomorphism. The
first row map is identity and the second is actual multiplication by t.
Native kernel and cokernel maps provide the outer rows.

The native connecting maps satisfy the resulting scalar-multiple naturality
equation. All kernels and quotients are the actual original scalar ones;
no expected comparison, change of layer, or prescribed boundary outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **Actual integer scalar multiplication gives the native endomorphism square.**
One has \(\psi_z\gg(t\,1_S)=1_S\gg\psi_{tz}\) on the original exact layer row.

**Context.** The maps use the canonical integer action on the native
preadditive short-complex hom group. Only native scalar associativity is used.

Source: derived here. -/
theorem scalarMultiple_square (e : End Y) (n : ℕ) (z t : ℤ) :
    layerScalarEndomorphism X e n z ≫ (t • 𝟙 (kernelLayerRangeSequence X e n)) =
      𝟙 (kernelLayerRangeSequence X e n) ≫ layerScalarEndomorphism X e n (t * z) := by
  change (z • 𝟙 _) ≫ (t • 𝟙 _) = 𝟙 _ ≫ ((t * z) • 𝟙 _)
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
    Category.id_comp, smul_smul, mul_comm z t]

/-- **The actual scalar-multiple square has its native snake-input morphism.**
The two middle maps are identity and original integer multiplication
by \(t\); the outer maps are the native kernel and cokernel maps of the square.

**Context.** All four rows use the same original exact layer sequence,
with its actual two scalar endomorphisms and native universal maps.

Source: derived here. -/
def scalarMultipleSnakeMap (X : E) (e : End Y) (n : ℕ) (z t : ℤ) :
    layerScalarSnake X e n z ⟶ layerScalarSnake X e n (t * z) where
  f₀ := kernel.map (layerScalarEndomorphism X e n z)
    (layerScalarEndomorphism X e n (t * z)) (𝟙 _) (t • 𝟙 _)
    (scalarMultiple_square (X := X) e n z t)
  f₁ := 𝟙 _
  f₂ := t • 𝟙 _
  f₃ := cokernel.map (layerScalarEndomorphism X e n z)
    (layerScalarEndomorphism X e n (t * z)) (𝟙 _) (t • 𝟙 _)
    (scalarMultiple_square (X := X) e n z t)
  comm₀₁ := by
    change kernel.map _ _ _ _ _ ≫ kernel.ι _ = kernel.ι _ ≫ _
    simp
  comm₁₂ := (scalarMultiple_square (X := X) e n z t).symm
  comm₂₃ := by
    change _ ≫ cokernel.π _ = cokernel.π _ ≫ cokernel.map _ _ _ _ _
    simp

/-- **The actual native boundaries retain scalar-multiple naturality.**
The equation is \(\delta_z\gg c_t=k_t\gg\delta_{tz}\), with
the actual native kernel and cokernel maps of the scalar-multiple square.

**Context.** Native snake naturality is applied to the constructed
actual four-row map, not to an expected boundary comparison.

Source: derived here. -/
theorem nativeConnecting_scalarMultiple_naturality (e : End Y) (n : ℕ) (z t : ℤ) :
    nativeConnecting X e n z ≫ (scalarMultipleSnakeMap X e n z t).f₃.τ₁ =
      (scalarMultipleSnakeMap X e n z t).f₀.τ₃ ≫ nativeConnecting X e n (t * z) :=
  ShortComplex.SnakeInput.naturality_δ (scalarMultipleSnakeMap X e n z t)

end MathlibExt.EndHomLayerBockstein
