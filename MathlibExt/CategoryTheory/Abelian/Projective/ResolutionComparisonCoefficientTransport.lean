/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonHomotopy

/-!
# Coefficient transformations across resolution comparisons

Let $P,Q\to X$ be projective resolutions in an abelian category, and let $F,G$ be additive
functors to a preadditive category. An augmented identity comparison $\phi:P\to Q$ gives mapped
homotopy equivalences $e_F,e_G$. For a coefficient transformation $\tau:F\Rightarrow G$, the
chain maps $e_G\tau_P e_F^{-1}$ and $\tau_Q$ are homotopic. The inverse transport
$e_G^{-1}\tau_Q e_F$ is homotopic to $\tau_P$. Their homotopy classes therefore agree.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {X : C} (P Q : ProjectiveResolution X)
variable {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $F,G$ additive functors to a
preadditive category, and $\tau:F\Rightarrow G$. An augmented identity comparison gives mapped
homotopy equivalences $e_F,e_G$. For the componentwise coefficient maps $\tau_P,\tau_Q$, forward
transport satisfies $e_G\tau_P e_F^{-1}\simeq\tau_Q$.

Source: derived here.
-/
def comparisonCoefficientConjugateHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : F ⟶ G) :
    Homotopy ((mappedComparisonEquivOfHom P Q F φ).inv ≫
        (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫
        (mappedComparisonEquivOfHom P Q G φ).hom)
      ((τ.mapHomologicalComplex (.down ℕ)).app Q.complex) := by
  let eF := mappedComparisonEquivOfHom P Q F φ
  let eG := mappedComparisonEquivOfHom P Q G φ
  change Homotopy (eF.inv ≫ (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫ eG.hom)
    ((τ.mapHomologicalComplex (.down ℕ)).app Q.complex)
  have h : eF.inv ≫ (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫ eG.hom =
      (eF.inv ≫ eF.hom) ≫ (τ.mapHomologicalComplex (.down ℕ)).app Q.complex := by
    rw [← comparisonEquivOfHom_coefficient_hom P Q φ τ, ← Category.assoc]
  rw [h]
  exact eF.homotopyInvHomId.compRightId _

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $F,G$ additive functors to a
preadditive category, and $\tau:F\Rightarrow G$. An augmented identity comparison gives mapped
homotopy equivalences $e_F,e_G$. For the componentwise coefficient maps $\tau_P,\tau_Q$, inverse
transport satisfies $e_G^{-1}\tau_Q e_F\simeq\tau_P$.

Source: derived here.
-/
def comparisonCoefficientInverseConjugateHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : F ⟶ G) :
    Homotopy ((mappedComparisonEquivOfHom P Q F φ).hom ≫
        (τ.mapHomologicalComplex (.down ℕ)).app Q.complex ≫
        (mappedComparisonEquivOfHom P Q G φ).inv)
      ((τ.mapHomologicalComplex (.down ℕ)).app P.complex) := by
  let eF := mappedComparisonEquivOfHom P Q F φ
  let eG := mappedComparisonEquivOfHom P Q G φ
  change Homotopy (eF.hom ≫ (τ.mapHomologicalComplex (.down ℕ)).app Q.complex ≫ eG.inv)
    ((τ.mapHomologicalComplex (.down ℕ)).app P.complex)
  have h : eF.hom ≫ (τ.mapHomologicalComplex (.down ℕ)).app Q.complex ≫ eG.inv =
      (eF.hom ≫ eF.inv) ≫ (τ.mapHomologicalComplex (.down ℕ)).app P.complex := by
    rw [← comparisonEquivOfHom_coefficient_inv P Q φ τ, ← Category.assoc]
  rw [h]
  exact eF.homotopyHomInvId.compRightId _

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $F,G$ additive functors to a
preadditive category, and $\tau:F\Rightarrow G$. An augmented identity comparison gives mapped
homotopy equivalences $e_F,e_G$. Writing $q$ for passage to homotopy classes, the coefficient
square is $q(e_G\tau_P e_F^{-1})=q(\tau_Q)$.

Source: derived here.
-/
theorem comparisonCoefficientConjugate_quotient (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : F ⟶ G) :
    (HomotopyCategory.quotient D _).map
        ((mappedComparisonEquivOfHom P Q F φ).inv ≫
          (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫
          (mappedComparisonEquivOfHom P Q G φ).hom) =
      (HomotopyCategory.quotient D _).map
        ((τ.mapHomologicalComplex (.down ℕ)).app Q.complex) :=
  HomotopyCategory.eq_of_homotopy _ _ (comparisonCoefficientConjugateHomotopy P Q φ τ)

/-- Let $P,Q\to X$ be projective resolutions in an abelian category, $F,G$ additive functors to a
preadditive category, and $\tau:F\Rightarrow G$. An augmented identity comparison gives mapped
homotopy equivalences $e_F,e_G$. Writing $q$ for passage to homotopy classes, inverse transport
satisfies $q(e_G^{-1}\tau_Q e_F)=q(\tau_P)$.

Source: derived here.
-/
theorem comparisonCoefficientInverseConjugate_quotient
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (τ : F ⟶ G) :
    (HomotopyCategory.quotient D _).map
        ((mappedComparisonEquivOfHom P Q F φ).hom ≫
          (τ.mapHomologicalComplex (.down ℕ)).app Q.complex ≫
          (mappedComparisonEquivOfHom P Q G φ).inv) =
      (HomotopyCategory.quotient D _).map
        ((τ.mapHomologicalComplex (.down ℕ)).app P.complex) :=
  HomotopyCategory.eq_of_homotopy _ _ (comparisonCoefficientInverseConjugateHomotopy P Q φ τ)

end CategoryTheory.ProjectiveResolution
