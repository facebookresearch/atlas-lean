/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.AdditivePathComparison

/-!
# Coefficient transport through actual additive path comparisons

The constructed additive path comparisons transport an actual natural
transformation between mapped-complex functors to the corresponding target
paths. The transported maps retain identities, compositions and the original
path-projection square.

Every comparison Isomorphism used here is the already-constructed native path
comparison. Natural transformations remain arbitrary actual coefficient data.
No K-injectivity or replacement-existence assertion is needed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

/-- **The actual transported coefficient map on target paths.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts and independent
universes, let `F,F' : C ⥤ D` be additive, and set `H_F=F_*`, `H_F'=F'_*`.
Let `θ : H_F ⟶ H_F'` be an arbitrary actual natural transformation and
`J : CochainComplex C ℤ`. Let \(a_{F,J}:H_F(P(J))\cong P(H_F(J))\)
and \(a_{F',J}\) be the constructed additive path comparisons.

The actual transported map is
\(t_{\theta,J}=a_{F',J}\circ\theta_{P(J)}\circ a_{F,J}^{-1}\)
from \(P(H_F(J))\) to \(P(H_F'(J))\). It retains the original coefficient
component on `P(J)`.

Source: derived here. -/
def additivePathCoefficientMap (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (J : CochainComplex C ℤ) :
    injectiveModelPath ((F.mapHomologicalComplex (.up ℤ)).obj J) ⟶
      injectiveModelPath ((F'.mapHomologicalComplex (.up ℤ)).obj J) :=
  (additiveMappedPathIso F J).inv ≫ θ.app (injectiveModelPath J) ≫
    (additiveMappedPathIso F' J).hom

/-- **Transport retains the identity coefficient map.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let `F:C ⥤ D`
be additive, and let `J : CochainComplex C ℤ`. Use the actual comparison
\(a_{F,J}:H_F(P(J))\cong P(H_F(J))\).

The actual coefficient transport satisfies
\(t_{1,J}=\operatorname{id}_{P(H_F(J))}\).

Source: derived here. -/
@[simp]
theorem additivePathCoefficientMap_id (F : C ⥤ D) [F.Additive]
    (J : CochainComplex C ℤ) :
    additivePathCoefficientMap F F (𝟙 (F.mapHomologicalComplex (.up ℤ))) J =
      𝟙 (injectiveModelPath ((F.mapHomologicalComplex (.up ℤ)).obj J)) := by
  simp [additivePathCoefficientMap]

/-- **Transport retains composition of actual coefficient maps.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let `F,F',F''`
be additive, and let `θ:H_F ⟶ H_F'` and `η:H_F' ⟶ H_F''` be actual natural
transformations. Let `J : CochainComplex C ℤ` and use the three constructed
additive path comparisons.

The actual maps satisfy \(t_{\eta,J}\circ t_{\theta,J}=t_{\eta\circ\theta,J}\).
The common comparison cancels by its actual Isomorphism identity.

Source: derived here. -/
@[reassoc]
theorem additivePathCoefficientMap_comp (F F' F'' : C ⥤ D)
    [F.Additive] [F'.Additive] [F''.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (η : F'.mapHomologicalComplex (.up ℤ) ⟶ F''.mapHomologicalComplex (.up ℤ))
    (J : CochainComplex C ℤ) :
    additivePathCoefficientMap F F' θ J ≫ additivePathCoefficientMap F' F'' η J =
      additivePathCoefficientMap F F'' (θ ≫ η) J := by
  simp [additivePathCoefficientMap, Category.assoc]

/-- **The original path projections commute with actual coefficient transport.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let `F,F'` be
additive, let `θ:H_F ⟶ H_F'` be an actual natural transformation, and let `J`
be an integer-indexed cochain complex. Let `t_{θ,J}` be the computed transport
through `a_{F,J},a_{F',J}`, and let `p` be the original signed path projection.

The exact coefficient square is
\(p_{H_F'(J)}\circ t_{\theta,J}=\theta_J\circ p_{H_F(J)}\).
It follows from the earned native path-projection characteristic and naturality
of the original coefficient transformation at `p_J`.

Source: derived here. -/
@[reassoc]
theorem additivePathCoefficientMap_projection (F F' : C ⥤ D)
    [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (J : CochainComplex C ℤ) :
    additivePathCoefficientMap F F' θ J ≫
        injectiveModelPathProjection ((F'.mapHomologicalComplex (.up ℤ)).obj J) =
      injectiveModelPathProjection ((F.mapHomologicalComplex (.up ℤ)).obj J) ≫ θ.app J := by
  have hn := θ.naturality (injectiveModelPathProjection J)
  dsimp [additivePathCoefficientMap]
  calc
    _ = (additiveMappedPathIso F J).inv ≫ θ.app (injectiveModelPath J) ≫
        ((additiveMappedPathIso F' J).hom ≫
          injectiveModelPathProjection ((F'.mapHomologicalComplex (.up ℤ)).obj J)) := by
      simp only [Category.assoc]
    _ = (additiveMappedPathIso F J).inv ≫ θ.app (injectiveModelPath J) ≫
        (F'.mapHomologicalComplex (.up ℤ)).map (injectiveModelPathProjection J) := by
      rw [additiveMappedPathIso_projection]
    _ = (additiveMappedPathIso F J).inv ≫
        (F.mapHomologicalComplex (.up ℤ)).map (injectiveModelPathProjection J) ≫ θ.app J := by
      rw [← hn]
    _ = (additiveMappedPathIso F J).inv ≫
        ((additiveMappedPathIso F J).hom ≫
          injectiveModelPathProjection ((F.mapHomologicalComplex (.up ℤ)).obj J)) ≫ θ.app J := by
      rw [additiveMappedPathIso_projection]
    _ = injectiveModelPathProjection ((F.mapHomologicalComplex (.up ℤ)).obj J) ≫ θ.app J := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]

/-- **Actual coefficient transport is additive.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let `F,F'`
be additive, and let `J : CochainComplex C ℤ`. Set `H_F=F_*` and `H_F'=F'_*`.
Use the computed comparison maps `a_{F,J}` and `a_{F',J}`.

The actual assignment \(\theta\mapsto a_{F',J}\circ\theta_{P(J)}
\circ a_{F,J}^{-1}\) is an additive homomorphism from coefficient natural
transformations to morphisms \(P(H_F(J))\to P(H_F'(J))\).
Its additivity is proved directly from natural-transformation components and
the bilinearity of composition, with no additivity outcome supplied as input.

Source: derived here. -/
def additivePathCoefficientAddMonoidHom (F F' : C ⥤ D)
    [F.Additive] [F'.Additive] (J : CochainComplex C ℤ) :
    (F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ)) →+
      (injectiveModelPath ((F.mapHomologicalComplex (.up ℤ)).obj J) ⟶
        injectiveModelPath ((F'.mapHomologicalComplex (.up ℤ)).obj J)) where
  toFun θ := additivePathCoefficientMap F F' θ J
  map_zero' := by simp [additivePathCoefficientMap]
  map_add' θ η := by
    simp [additivePathCoefficientMap, Preadditive.comp_add, Preadditive.add_comp]

/-- **Scalar coefficients retain their actual scalar on the target path.**

**Hypotheses.** Let `C,D` be preadditive with binary biproducts, let `F` be
additive, let `J : CochainComplex C ℤ`, and let `n : ℕ`. Set `H_F=F_*` and
use the actual coefficient transformation \(n\operatorname{id}_{H_F}\).

Its transported path map is exactly
\(n\operatorname{id}_{P(H_F(J))}\). The computation uses the actual native
comparison and its inverse identity, so no identity choice of the comparison
is assumed.

Source: derived here. -/
theorem additivePathCoefficientMap_nsmul_id (F : C ⥤ D) [F.Additive]
    (J : CochainComplex C ℤ) (n : ℕ) :
    additivePathCoefficientMap F F (n • 𝟙 (F.mapHomologicalComplex (.up ℤ))) J =
      n • 𝟙 (injectiveModelPath ((F.mapHomologicalComplex (.up ℤ)).obj J)) := by
  simp [additivePathCoefficientMap, Preadditive.comp_nsmul, Preadditive.nsmul_comp]

end CochainComplex
