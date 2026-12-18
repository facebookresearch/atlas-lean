/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomGradedBocksteinSquares
public import MathlibExt.Algebra.Category.ModuleCat.EndHomTensorGradedSequences
public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryNaturality

/-!
# Actual Bockstein compatibility of functorial coefficient tensor transport

Coefficient tensor maps induce actual morphisms of the intrinsic graded
short exact sequences. Their integer-scalar endomorphisms commute, so native
kernel and cokernel maps give the outer rows of a genuine snake-input map.
The original native and coordinate Bockstein maps satisfy its naturality.

The scalar is an integer acting on the actual Hom modules. The coefficient
ring is any commutative ring; no coefficient flatness, expected tensor-kernel
comparison, or duplicate endomorphism complex is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe uR vM

namespace MathlibExt.EndHomTensorCoefficient

variable {R : Type uR} [CommRing R] {X Y N N' : ModuleCat.{max uR vM} R}

/-- **The actual coefficient sequence map commutes with original integer scalars.**
The equality is \(\psi_{N,z}\gg T_u=T_u\gg\psi_{N',z}\).

**Context.** The original graded-layer map and canonical integer
action on the native short-complex Hom group prove this actual scalar square.

Source: derived here. -/
theorem tensorKernelLayerMap_scalar_commutes (e : End Y) (u : N ⟶ N') (n : ℕ) (z : ℤ) :
    EndHomLayerBockstein.layerScalarEndomorphism X (tensorTargetEnd N e) n z ≫
        tensorKernelLayerMap e u n =
      tensorKernelLayerMap e u n ≫
        EndHomLayerBockstein.layerScalarEndomorphism X (tensorTargetEnd N' e) n z := by
  change (z • 𝟙 _) ≫ tensorKernelLayerMap e u n = tensorKernelLayerMap e u n ≫ (z • 𝟙 _)
  rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, Category.comp_id]

/-- **The actual tensor coefficient map induces a native scalar snake-input morphism.**
For original \(u:N\to N'\), \(e\in\operatorname{End}(Y)\),
\(n\in\mathbb N\), \(z\in\mathbb Z\), the map is
\(\Sigma_u:\Sigma_{X,e_N,n,z}\to\Sigma_{X,e_{N'},n,z}\).
Its middle rows are \(T_u\); the outer rows are the native kernel
and cokernel maps of the actual integer-scalar square.

**Context.** Both inputs are the original intrinsic tensor-operator
snake inputs. Their endomorphism complexes are retained, not duplicated or prescribed.

Source: derived here. -/
def tensorBocksteinSnakeMap (e : End Y) (u : N ⟶ N') (n : ℕ) (z : ℤ) :
    EndHomLayerBockstein.layerScalarSnake X (tensorTargetEnd N e) n z ⟶
      EndHomLayerBockstein.layerScalarSnake X (tensorTargetEnd N' e) n z :=
  EndHomLayerBockstein.operatorSquareSnakeMap (tensorTargetEnd N e) (tensorTargetEnd N' e)
    (coefficientHomMap u) (coefficientHomMap_operator_square e u) n z

/-- **The actual native Bockstein maps retain tensor-coefficient naturality.**
The equation is \(\delta_N\gg C_u=K_u\gg\delta_{N'}\), with
the actual native scalar-kernel and scalar-cokernel coefficient maps.

**Context.** This is native snake naturality for the original constructed
four-row morphism, without a flatness or expected connecting-map premise.

Source: derived here. -/
theorem nativeBockstein_tensorCoefficient_naturality (e : End Y) (u : N ⟶ N')
    (n : ℕ) (z : ℤ) :
    EndHomLayerBockstein.nativeConnecting X (tensorTargetEnd N e) n z ≫
        (tensorBocksteinSnakeMap e u n z).f₃.τ₁ =
      (tensorBocksteinSnakeMap e u n z).f₀.τ₃ ≫
        EndHomLayerBockstein.nativeConnecting X (tensorTargetEnd N' e) n z :=
  ShortComplex.SnakeInput.naturality_δ (tensorBocksteinSnakeMap e u n z)

/-- **The actual right kernel coefficient coordinate map.**
For the actual \(u:N\to N'\), \(e\), \(n\), \(z\), the map is
\(k_u=\kappa_N^{-1}\gg K_u\gg\kappa_{N'}\).
Here \(\kappa_N\) is the native right scalar-kernel chart for
\(\Sigma_{X,e_N,n,z}\), and \(K_u\) is the actual native kernel-row map.

Source: derived here. -/
def tensorRightKernelCoordinateMap (e : End Y) (u : N ⟶ N') (n : ℕ) (z : ℤ) :
    ModuleCat.of ℤ ((EndHomLayerBockstein.layerScalarEndomorphism X
      (tensorTargetEnd N e) n z).τ₃.hom.ker) ⟶
    ModuleCat.of ℤ ((EndHomLayerBockstein.layerScalarEndomorphism X
      (tensorTargetEnd N' e) n z).τ₃.hom.ker) :=
  ((EndHomLayerBockstein.rightKernelChart X (tensorTargetEnd N e) n z).inv ≫
    (tensorBocksteinSnakeMap e u n z).f₀.τ₃) ≫
      (EndHomLayerBockstein.rightKernelChart X (tensorTargetEnd N' e) n z).hom

/-- **The actual left quotient coefficient coordinate map.**
For the actual \(u:N\to N'\), \(e\), \(n\), \(z\), the map is
\(c_u=\chi_N^{-1}\gg C_u\gg\chi_{N'}\).
Here \(\chi_N\) is the native left scalar-cokernel chart for
\(\Sigma_{X,e_N,n,z}\), and \(C_u\) is its actual native cokernel-row map.

Source: derived here. -/
def tensorLeftCokernelCoordinateMap (e : End Y) (u : N ⟶ N') (n : ℕ) (z : ℤ) :
    ModuleCat.of ℤ ((EndHom.kernelLayerRangeSequence X (tensorTargetEnd N e) n).X₁ ⧸
      (EndHomLayerBockstein.layerScalarEndomorphism X (tensorTargetEnd N e) n z).τ₁.hom.range) ⟶
    ModuleCat.of ℤ ((EndHom.kernelLayerRangeSequence X (tensorTargetEnd N' e) n).X₁ ⧸
      (EndHomLayerBockstein.layerScalarEndomorphism X (tensorTargetEnd N' e) n z).τ₁.hom.range) :=
  ((EndHomLayerBockstein.leftCokernelChart X (tensorTargetEnd N e) n z).inv ≫
    (tensorBocksteinSnakeMap e u n z).f₃.τ₁) ≫
      (EndHomLayerBockstein.leftCokernelChart X (tensorTargetEnd N' e) n z).hom

/-- **The actual coordinate Bockstein maps retain tensor-coefficient naturality.**
The equality is \(\partial_N\gg c_u=k_u\gg\partial_{N'}\)
with the actual right-kernel and left-quotient coordinate maps.

**Context.** The native boundary equation is conjugated only by the
original module charts. No expected tensor-boundary comparison is assumed.

Source: derived here. -/
theorem coordinateBockstein_tensorCoefficient_naturality (e : End Y) (u : N ⟶ N')
    (n : ℕ) (z : ℤ) :
    EndHomLayerBockstein.connectingCoordinates X (tensorTargetEnd N e) n z ≫
        tensorLeftCokernelCoordinateMap e u n z =
      tensorRightKernelCoordinateMap e u n z ≫
        EndHomLayerBockstein.connectingCoordinates X (tensorTargetEnd N' e) n z := by
  simp only [EndHomLayerBockstein.connectingCoordinates, tensorLeftCokernelCoordinateMap,
    tensorRightKernelCoordinateMap, Category.assoc, Iso.hom_inv_id_assoc]
  simpa only [Category.assoc] using
    congrArg (fun f =>
      (EndHomLayerBockstein.rightKernelChart X (tensorTargetEnd N e) n z).inv ≫ f ≫
        (EndHomLayerBockstein.leftCokernelChart X (tensorTargetEnd N' e) n z).hom)
      (nativeBockstein_tensorCoefficient_naturality e u n z)

end MathlibExt.EndHomTensorCoefficient
