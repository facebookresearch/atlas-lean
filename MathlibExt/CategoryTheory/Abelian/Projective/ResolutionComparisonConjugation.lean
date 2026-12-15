/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonHomotopy
public import MathlibExt.CategoryTheory.Abelian.Projective.OriginalResolutionNaturalEnd
public import Mathlib.CategoryTheory.Conj

/-!
# Coefficient endomorphisms and comparison conjugation

Let $P,Q\to X$ be projective resolutions and $\phi:P\to Q$ an augmented identity comparison. Its
homotopy equivalence $e_\phi$ induces an isomorphism $i_\phi:qP\cong qQ$ of homotopy classes. A
natural endomorphism $\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$ acts componentwise by
$\Theta_P(\rho)$. Conjugation satisfies $i_\phi q(\Theta_P(\rho))i_\phi^{-1}
=q(\Theta_Q(\rho))$, and the corresponding chain maps are homotopic. Products and powers of
natural coefficient endomorphisms retain this equality.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X : C} (P Q : ProjectiveResolution X)

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. Passage to homotopy classes $q$ sends the comparison
homotopy equivalence to the isomorphism $i_\phi$.

Source: derived here.
-/
def comparisonIsoOfHom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (HomotopyCategory.quotient C _).obj P.complex ≅
      (HomotopyCategory.quotient C _).obj Q.complex :=
  HomotopyCategory.isoOfHomotopyEquiv (comparisonEquivOfHom P Q φ)

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. For $\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$, write
$\Theta_R(\rho)$ for its componentwise action on a resolution $R$. Then
$e_\phi\Theta_P(\rho)e_\phi^{-1}\simeq\Theta_Q(\rho)$.

Source: derived here.
-/
def comparisonNaturalEndConjugateHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : 𝟭 C ⟶ 𝟭 C) :
    Homotopy ((comparisonEquivOfHom P Q φ).inv ≫ (originalEndHom P τ).hom ≫
        (comparisonEquivOfHom P Q φ).hom) (originalEndHom Q τ).hom := by
  let e := comparisonEquivOfHom P Q φ
  change Homotopy (e.inv ≫ (originalEndHom P τ).hom ≫ e.hom) (originalEndHom Q τ).hom
  have h : e.inv ≫ (originalEndHom P τ).hom ≫ e.hom =
      (e.inv ≫ e.hom) ≫ (originalEndHom Q τ).hom := by
    rw [originalEndHom_naturality, ← Category.assoc]
  rw [h]
  exact e.homotopyInvHomId.compRightId (originalEndHom Q τ).hom

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. For $\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$ and
componentwise actions $\Theta_P,\Theta_Q$, inverse transport satisfies
$e_\phi^{-1}\Theta_Q(\rho)e_\phi\simeq\Theta_P(\rho)$.

Source: derived here.
-/
def comparisonNaturalEndInverseConjugateHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : 𝟭 C ⟶ 𝟭 C) :
    Homotopy ((comparisonEquivOfHom P Q φ).hom ≫ (originalEndHom Q τ).hom ≫
        (comparisonEquivOfHom P Q φ).inv) (originalEndHom P τ).hom := by
  let e := comparisonEquivOfHom P Q φ
  change Homotopy (e.hom ≫ (originalEndHom Q τ).hom ≫ e.inv) (originalEndHom P τ).hom
  have h : e.hom ≫ (originalEndHom Q τ).hom ≫ e.inv =
      (e.hom ≫ e.inv) ≫ (originalEndHom P τ).hom := by
    rw [originalEndHom_naturality, ← Category.assoc]
  rw [h]
  exact e.homotopyHomInvId.compRightId (originalEndHom P τ).hom

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. For an augmented reverse map $\psi:Q\to P$ and
$\rho:\mathrm{Id}\Rightarrow\mathrm{Id}$, the componentwise actions satisfy
$\phi\Theta_P(\rho)\psi\simeq\Theta_Q(\rho)$.

Source: derived here.
-/
def comparisonNaturalEndBothConjugateHomotopy
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (τ : 𝟭 C ⟶ 𝟭 C) :
    Homotopy (ψ.hom ≫ (originalEndHom P τ).hom ≫ φ.hom) (originalEndHom Q τ).hom := by
  have h := (comparisonEquivOfHom_inverseHomotopy P Q φ ψ).symm.compRight
    ((originalEndHom P τ).hom ≫ φ.hom)
  have hc := comparisonNaturalEndConjugateHomotopy P Q φ τ
  exact h.trans hc

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. For a natural identity endomorphism $\rho$ and every
natural $k$, its componentwise chain actions satisfy
$e_\phi\Theta_P(\rho)^ke_\phi^{-1}\simeq\Theta_Q(\rho)^k$.

Source: derived here.
-/
def comparisonNaturalEndPowerHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : End (𝟭 C)) (k : ℕ) :
    Homotopy ((comparisonEquivOfHom P Q φ).inv ≫ ((originalEndMap P τ) ^ k).asHom ≫
        (comparisonEquivOfHom P Q φ).hom) ((originalEndMap Q τ) ^ k).asHom := by
  rw [← originalEndMap_pow P τ k, ← originalEndMap_pow Q τ k,
    originalEndMap_asHom P (τ ^ k), originalEndMap_asHom Q (τ ^ k)]
  exact comparisonNaturalEndConjugateHomotopy P Q φ (τ ^ k).asHom

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. For a natural identity endomorphism $\rho$ with
componentwise action $\Theta_R(\rho)$, conjugation gives $i_\phi
q(\Theta_P(\rho))i_\phi^{-1}=q(\Theta_Q(\rho))$.

Source: derived here.
-/
theorem comparisonIsoOfHom_naturalEnd_conj (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : End (𝟭 C)) :
    (comparisonIsoOfHom P Q φ).conj
        ((HomotopyCategory.quotient C _).mapEnd (originalEndMap P τ)) =
      (HomotopyCategory.quotient C _).mapEnd (originalEndMap Q τ) := by
  apply End.ext
  rw [Iso.conj_apply_asHom]
  change (HomotopyCategory.quotient C _).map (comparisonEquivOfHom P Q φ).inv ≫
      (HomotopyCategory.quotient C _).map (originalEndMap P τ).asHom ≫
      (HomotopyCategory.quotient C _).map (comparisonEquivOfHom P Q φ).hom =
    (HomotopyCategory.quotient C _).map (originalEndMap Q τ).asHom
  rw [← (HomotopyCategory.quotient C _).map_comp,
    ← (HomotopyCategory.quotient C _).map_comp,
    originalEndMap_asHom, originalEndMap_asHom]
  exact HomotopyCategory.eq_of_homotopy _ _
    (comparisonNaturalEndConjugateHomotopy P Q φ τ.asHom)

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. For a natural identity endomorphism $\rho$ and its
componentwise chain action $\Theta$, every natural power satisfies $i_\phi
q(\Theta_P(\rho))^ki_\phi^{-1}=q(\Theta_Q(\rho))^k$.

Source: derived here.
-/
theorem comparisonIsoOfHom_naturalEnd_conj_pow (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : End (𝟭 C)) (k : ℕ) :
    (comparisonIsoOfHom P Q φ).conj
        (((HomotopyCategory.quotient C _).mapEnd (originalEndMap P τ)) ^ k) =
      ((HomotopyCategory.quotient C _).mapEnd (originalEndMap Q τ)) ^ k := by
  rw [Iso.conj_pow, comparisonIsoOfHom_naturalEnd_conj]

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ an augmented
identity comparison, with homotopy equivalence $e_\phi$ and induced isomorphism $i_\phi:qP\cong
qQ$, where $q$ denotes homotopy classes. For natural identity endomorphisms $\rho,\sigma$ and
componentwise action $\Theta$, conjugation sends $q(\Theta_P(\rho))q(\Theta_P(\sigma))$ to
$q(\Theta_Q(\rho))q(\Theta_Q(\sigma))$.

Source: derived here.
-/
theorem comparisonIsoOfHom_naturalEnd_conj_mul (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ σ : End (𝟭 C)) :
    (comparisonIsoOfHom P Q φ).conj
        ((HomotopyCategory.quotient C _).mapEnd (originalEndMap P τ) *
          (HomotopyCategory.quotient C _).mapEnd (originalEndMap P σ)) =
      (HomotopyCategory.quotient C _).mapEnd (originalEndMap Q τ) *
        (HomotopyCategory.quotient C _).mapEnd (originalEndMap Q σ) := by
  rw [map_mul, comparisonIsoOfHom_naturalEnd_conj, comparisonIsoOfHom_naturalEnd_conj]

end CategoryTheory.ProjectiveResolution
