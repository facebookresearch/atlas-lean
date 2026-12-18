/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeSnakeBoundaryFunctorCompatibility
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Actual natural coefficient transformations of mapped snake inputs

Let \(F,G:C\to E\) preserve zero morphisms and have the actual selected
preservation data for a native snake input \(S\). Every natural transformation
\(\tau:F\Rightarrow G\) gives a morphism of the two actual mapped snake inputs.
Its four row maps are the original native short-complex maps of \(\tau\).

The construction respects identities and composition, and a natural isomorphism
gives an isomorphism of actual inputs. The native positive boundary square is
proved by snake naturality, with no assumption that its comparison commutes.
Scalar transformations are included without requiring their components monic.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : SnakeInput C) {F G H : C ⥤ E}
  [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]

/-- **The actual natural coefficient map of mapped snake inputs.** Let
\(S\) be a native snake input in abelian \(C\), and \(F,G:C\to E\) preserve
zero morphisms with their actual selected data \(h_F,h_G\). For
\(\tau:F\Rightarrow G\), use the original four row maps
\[
T(\tau)_i=S.L_i.\operatorname{mapNatTrans}(\tau).
\]
Naturality of \(\tau\) at the actual vertical maps proves all three squares.

Source: derived here. -/
def mapTransformation (hF : MapsSelectedRows S F) (hG : MapsSelectedRows S G)
    (τ : F ⟶ G) : S.mapSelected F hF ⟶ S.mapSelected G hG where
  f₀ := S.L₀.mapNatTrans τ
  f₁ := S.L₁.mapNatTrans τ
  f₂ := S.L₂.mapNatTrans τ
  f₃ := S.L₃.mapNatTrans τ
  comm₀₁ := by
    apply ShortComplex.Hom.ext
    · exact (τ.naturality S.v₀₁.τ₁).symm
    · exact (τ.naturality S.v₀₁.τ₂).symm
    · exact (τ.naturality S.v₀₁.τ₃).symm
  comm₁₂ := by
    apply ShortComplex.Hom.ext
    · exact (τ.naturality S.v₁₂.τ₁).symm
    · exact (τ.naturality S.v₁₂.τ₂).symm
    · exact (τ.naturality S.v₁₂.τ₃).symm
  comm₂₃ := by
    apply ShortComplex.Hom.ext
    · exact (τ.naturality S.v₂₃.τ₁).symm
    · exact (τ.naturality S.v₂₃.τ₂).symm
    · exact (τ.naturality S.v₂₃.τ₃).symm

/-- **Identity coefficient transformation.** For \(S,F,h_F\), the actual
row construction preserves the identity:
\[
T(1_F)=1_{FS}.
\]

Source: derived here. -/
theorem mapTransformation_id (hF : MapsSelectedRows S F) :
    S.mapTransformation hF hF (𝟙 F) = 𝟙 (S.mapSelected F hF) := by
  apply ShortComplex.SnakeInput.Hom.ext <;> rfl

/-- **Composition of actual natural coefficient transformations.** For
\(F,G,H:C\to E\), their selected data and \(\tau:F\Rightarrow G\),
\(\sigma:G\Rightarrow H\),
\[
T(\tau\sigma)=T(\tau)T(\sigma).
\]
The four actual row maps retain the original componentwise composition.

Source: derived here. -/
theorem mapTransformation_comp (hF : MapsSelectedRows S F)
    (hG : MapsSelectedRows S G) (hH : MapsSelectedRows S H)
    (τ : F ⟶ G) (σ : G ⟶ H) :
    S.mapTransformation hF hH (τ ≫ σ) =
      S.mapTransformation hF hG τ ≫ S.mapTransformation hG hH σ := by
  apply ShortComplex.SnakeInput.Hom.ext <;> rfl

/-- **An actual natural coefficient isomorphism of mapped snake inputs.**
For \(S,F,G,h_F,h_G\) and a natural isomorphism \(e:F\cong G\), the two
original natural row maps give
\[
T(e):FS\cong GS.
\]
Its inverse is the row map of \(e^{-1}\), not a chosen replacement inverse.

Source: derived here. -/
def mapTransformationIso (hF : MapsSelectedRows S F) (hG : MapsSelectedRows S G)
    (e : F ≅ G) : S.mapSelected F hF ≅ S.mapSelected G hG where
  hom := S.mapTransformation hF hG e.hom
  inv := S.mapTransformation hG hF e.inv
  hom_inv_id := by
    rw [← S.mapTransformation_comp hF hG hF, e.hom_inv_id, S.mapTransformation_id hF]
  inv_hom_id := by
    rw [← S.mapTransformation_comp hG hF hG, e.inv_hom_id, S.mapTransformation_id hG]

/-- **Native boundary naturality for actual coefficient transformations.**
For \(S,F,G,h_F,h_G\) and \(\tau:F\Rightarrow G\),
\[
(FS).\delta\,\tau_{S.L_3.X_1}
 =\tau_{S.L_0.X_3}(GS).\delta.
\]
This is native snake naturality for the constructed four-row morphism.

Source: derived here. -/
theorem mapTransformation_δ (hF : MapsSelectedRows S F) (hG : MapsSelectedRows S G)
    (τ : F ⟶ G) :
    (S.mapSelected F hF).δ ≫ τ.app S.L₃.X₁ =
      τ.app S.L₀.X₃ ≫ (S.mapSelected G hG).δ :=
  naturality_δ (S.mapTransformation hF hG τ)

/-- **The boundary square uses the original functor images.** For
\(S,F,G,h_F,h_G\) and \(\tau:F\Rightarrow G\), the proved native boundary
comparison yields
\[
F(S.\delta)\tau_{S.L_3.X_1}
 =\tau_{S.L_0.X_3}G(S.\delta).
\]
No boundary-commutation field was inserted in the selected data.

Source: derived here. -/
theorem mapped_original_δ_naturality (hF : MapsSelectedRows S F)
    (hG : MapsSelectedRows S G) (τ : F ⟶ G) :
    F.map S.δ ≫ τ.app S.L₃.X₁ = τ.app S.L₀.X₃ ≫ G.map S.δ := by
  rw [S.map_δ F hF, S.map_δ G hG]
  exact S.mapTransformation_δ hF hG τ

/-- **Actual scalar coefficient transformations obey the boundary square.**
For \(S,F,h_F\) and \(n\in\mathbb N\), use the native natural transformation
\(n\,1_F\). Its components may fail to be monic. The actual mapped boundary
satisfies
\[
(FS).\delta\,(n\,1)= (n\,1)(FS).\delta.
\]

Source: derived here. -/
theorem mapTransformation_nsmul_δ (hF : MapsSelectedRows S F) (n : ℕ) :
    (S.mapSelected F hF).δ ≫ ((n • 𝟙 F).app S.L₃.X₁) =
      ((n • 𝟙 F).app S.L₀.X₃) ≫ (S.mapSelected F hF).δ :=
  S.mapTransformation_δ hF hF (n • 𝟙 F)

end CategoryTheory.ShortComplex.SnakeInput
