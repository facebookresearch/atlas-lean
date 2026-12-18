/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomGradedEndpointIsomorphisms
public import MathlibExt.CategoryTheory.Preadditive.EndHomLayerBoundaryNaturality

/-!
# Actual graded operator squares transport native Bockstein maps

An actual original Hom-operator square induces the graded short exact
sequence map. Its integer-scalar endomorphisms commute, so native kernel
and cokernel maps produce a genuine morphism between the two existing
scalar snake inputs. The original native Bockstein maps satisfy naturality.

An actual endpoint isomorphism earns an isomorphism of the graded rows and
of their native scalar-kernel columns. A zero source boundary therefore
forces the target native boundary to be zero. No expected sequence or
boundary isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHomLayerBockstein

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X X' Y Y' : E}

/-- **The actual graded operator sequence map commutes with integer scalars.**
One has \(\psi_z\gg T_L=T_L\gg\psi'_z\), with both original
scalar endomorphisms of the actual graded rows.

**Context.** The sequence map comes from the actual integer-linear
operator square; native preadditive scalar bilinearity proves this equality.

Source: derived here. -/
theorem gradedSquare_scalar_commutes (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (EndHom.postOperator X e) = (EndHom.postOperator X' e').comp L)
    (n : ℕ) (z : ℤ) :
    layerScalarEndomorphism X e n z ≫ EndHom.kernelLayerRangeSquare e e' L hL n =
      EndHom.kernelLayerRangeSquare e e' L hL n ≫ layerScalarEndomorphism X' e' n z := by
  change (z • 𝟙 _) ≫ EndHom.kernelLayerRangeSquare e e' L hL n =
    EndHom.kernelLayerRangeSquare e e' L hL n ≫ (z • 𝟙 _)
  rw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul, Category.comp_id]

/-- **The actual graded operator square maps the existing native scalar snake inputs.**
For \(L:\operatorname{Hom}(X,Y)\to\operatorname{Hom}(X',Y')\),
\(LP_e=P_{e'}L\), the actual four-row map is
\(\Sigma_L:\Sigma_{X,e,n,z}\to\Sigma_{X',e',n,z}\).
Its two middle rows are the original graded sequence map; the outer
maps are native kernel and cokernel maps of its actual scalar square.

**Context.** Both scalar endomorphism complexes are the existing native
ones. The construction creates only their actual four-row morphism.

Source: derived here. -/
def operatorSquareSnakeMap (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (EndHom.postOperator X e) = (EndHom.postOperator X' e').comp L)
    (n : ℕ) (z : ℤ) : layerScalarSnake X e n z ⟶ layerScalarSnake X' e' n z where
  f₀ := kernel.map (layerScalarEndomorphism X e n z) (layerScalarEndomorphism X' e' n z)
    (EndHom.kernelLayerRangeSquare e e' L hL n) (EndHom.kernelLayerRangeSquare e e' L hL n)
    (gradedSquare_scalar_commutes e e' L hL n z)
  f₁ := EndHom.kernelLayerRangeSquare e e' L hL n
  f₂ := EndHom.kernelLayerRangeSquare e e' L hL n
  f₃ := cokernel.map (layerScalarEndomorphism X e n z) (layerScalarEndomorphism X' e' n z)
    (EndHom.kernelLayerRangeSquare e e' L hL n) (EndHom.kernelLayerRangeSquare e e' L hL n)
    (gradedSquare_scalar_commutes e e' L hL n z)
  comm₀₁ := by
    change kernel.map _ _ _ _ _ ≫ kernel.ι _ = kernel.ι _ ≫ _
    simp
  comm₁₂ := (gradedSquare_scalar_commutes e e' L hL n z).symm
  comm₂₃ := by
    change _ ≫ cokernel.π _ = cokernel.π _ ≫ cokernel.map _ _ _ _ _
    simp

/-- **The actual native Bockstein maps retain graded-operator-square naturality.**
The equation is \(\delta_e\gg C_L=K_L\gg\delta_{e'}\) for the
actual native scalar-cokernel and scalar-kernel row maps.

**Context.** The native snake naturality theorem applies to the
constructed actual four-row morphism, not to an expected boundary comparison.

Source: derived here. -/
theorem nativeConnecting_operatorSquare_naturality (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (EndHom.postOperator X e) = (EndHom.postOperator X' e').comp L)
    (n : ℕ) (z : ℤ) :
    nativeConnecting X e n z ≫ (operatorSquareSnakeMap e e' L hL n z).f₃.τ₁ =
      (operatorSquareSnakeMap e e' L hL n z).f₀.τ₃ ≫ nativeConnecting X' e' n z :=
  ShortComplex.SnakeInput.naturality_δ (operatorSquareSnakeMap e e' L hL n z)

/-- **An actual endpoint isomorphism reflects zero of the original native boundary.**
For \(t:Y\cong Y'\) intertwining \(e,e'\), zero of the source
native boundary forces zero of the target native boundary in the same layer and scalar.

**Context.** The endpoint graded-row isomorphism is constructed from
actual inverse maps, so the native scalar-kernel map is an isomorphism.
No desired sequence-isomorphism or target-zero premise is assumed.

Source: derived here. -/
theorem nativeConnecting_zero_target_of_endpointIso (t : Y ≅ Y') (e : End Y) (e' : End Y')
    (ht : e.asHom ≫ t.hom = t.hom ≫ e'.asHom) (n : ℕ) (z : ℤ)
    (hδ : nativeConnecting X e n z = 0) : nativeConnecting X e' n z = 0 := by
  let L := (CategoryTheory.Linear.homCongr ℤ (Iso.refl X) t).toLinearMap
  let hL := EndHom.endpointOperatorSquare (X := X) t e e' ht
  let M := EndHom.kernelLayerRangeSquare e e' L hL n
  letI : IsIso M := (EndHom.endpointKernelLayerIso (X := X) t e e' ht n).isIso_hom
  let f := operatorSquareSnakeMap e e' L hL n z
  letI : IsIso f.f₀ := inferInstance
  letI : IsIso f.f₀.τ₃ := inferInstance
  have hn := nativeConnecting_operatorSquare_naturality e e' L hL n z
  change nativeConnecting X e n z ≫ f.f₃.τ₁ = f.f₀.τ₃ ≫ nativeConnecting X e' n z at hn
  rw [hδ, zero_comp] at hn
  apply (cancel_epi f.f₀.τ₃).mp
  rw [← hn, comp_zero]

end MathlibExt.EndHomLayerBockstein
