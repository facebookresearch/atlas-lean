/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans

/-!
# Augmented comparisons of projective resolutions

Let $P_\bullet\to X$ and $Q_\bullet\to X$ be projective resolutions in an abelian category. An
augmented map $\phi:P\to Q$ over $1_X$ extends to a homotopy equivalence whose inverse is an
augmented lift of $1_X$. A second supplied reverse map can be retained as the inverse, with both
inverse identities proved up to chain homotopy. Additive coefficient functors preserve these
equivalences and their coefficient naturality squares.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X : C} (P Q T : ProjectiveResolution X)

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. The map $\phi$ extends to a homotopy equivalence
$e_\phi$ with inverse the identity lift $\lambda_{Q,P}:Q\to P$.

Source: derived here.
-/
def comparisonEquivOfHom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    HomotopyEquiv P.complex Q.complex :=
  (homotopyEquiv P Q).copy (liftHomotopy (𝟙 X) _ _
    (liftHom (𝟙 X) P Q).hom_comp_π φ.hom_comp_π)

@[simp] theorem comparisonEquivOfHom_hom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (comparisonEquivOfHom P Q φ).hom = φ.hom := rfl

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. The inverse of the computed homotopy equivalence is
the augmented identity lift $\lambda_{Q,P}:Q\to P$.

Source: derived here.
-/
@[simp] theorem comparisonEquivOfHom_inv (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (comparisonEquivOfHom P Q φ).inv = lift (𝟙 X) Q P := rfl

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. Every augmented reverse map $\psi:Q\to P$ over $1_X$
is homotopic to $e_\phi^{-1}$, the identity lift from $Q$ to $P$.

Source: derived here.
-/
def comparisonEquivOfHom_inverseHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) :
    Homotopy (comparisonEquivOfHom P Q φ).inv ψ.hom :=
  liftHomotopy (𝟙 X) _ _ (liftHom (𝟙 X) Q P).hom_comp_π ψ.hom_comp_π

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. A supplied augmented reverse map $\psi:Q\to P$ gives
a homotopy equivalence with forward map $\phi$ and inverse $\psi$. Both products are homotopic
to identity.

Source: derived here.
-/
def comparisonEquivOfHoms (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) : HomotopyEquiv P.complex Q.complex :=
  ((comparisonEquivOfHom P Q φ).symm.copy
    (comparisonEquivOfHom_inverseHomotopy P Q φ ψ)).symm

@[simp] theorem comparisonEquivOfHoms_hom (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) :
    (comparisonEquivOfHoms P Q φ ψ).hom = φ.hom := rfl

@[simp] theorem comparisonEquivOfHoms_inv (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q P (𝟙 X)) :
    (comparisonEquivOfHoms P Q φ ψ).inv = ψ.hom := rfl

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. The forward map satisfies $\pi_Q\phi=\pi_P$, where
$\pi_P,\pi_Q$ are the resolution augmentations.

Source: derived here.
-/
@[reassoc]
theorem comparisonEquivOfHom_hom_π (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (comparisonEquivOfHom P Q φ).hom ≫ Q.π = P.π := by
  simpa only [comparisonEquivOfHom_hom, Functor.map_id, Category.comp_id] using φ.hom_comp_π

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. The computed reverse identity lift $\lambda_{Q,P}$
satisfies $\pi_P\lambda_{Q,P}=\pi_Q$.

Source: derived here.
-/
@[reassoc]
theorem comparisonEquivOfHom_inv_π (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (comparisonEquivOfHom P Q φ).inv ≫ P.π = Q.π := by
  change (homotopyEquiv P Q).inv ≫ P.π = Q.π
  exact homotopyEquiv_inv_π P Q

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. For a resolution $T\to X$ and augmented $\psi:Q\to T$
over $1_X$, the homotopy equivalence of their composite has forward map $\psi\phi$.

Source: derived here.
-/
theorem comparisonEquivOfHom_comp_hom (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q T (𝟙 X)) :
    (comparisonEquivOfHom P T ((φ.comp ψ).cast (Category.id_comp (𝟙 X)))).hom =
      (comparisonEquivOfHom P Q φ).hom ≫ (comparisonEquivOfHom Q T ψ).hom := rfl

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. For a resolution $T\to X$ and augmented $\psi:Q\to T$
over $1_X$, the inverse lift $\lambda_{T,P}$ is homotopic to $\lambda_{Q,P}\lambda_{T,Q}$.

Source: derived here.
-/
def comparisonEquivOfHom_comp_invHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (ψ : ProjectiveResolution.Hom Q T (𝟙 X)) :
    Homotopy (comparisonEquivOfHom P T ((φ.comp ψ).cast (Category.id_comp (𝟙 X)))).inv
      ((comparisonEquivOfHom Q T ψ).inv ≫ (comparisonEquivOfHom P Q φ).inv) := by
  simpa only [comparisonEquivOfHom_inv, Category.id_comp] using
    liftCompHomotopy (𝟙 X) (𝟙 X) T Q P

variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. An additive functor $F$ to a preadditive category
sends the comparison homotopy equivalence to one with maps $F_*(\phi)$ and $F_*(\lambda_{Q,P})$,
where $F_*$ denotes componentwise complex transport.

Source: derived here.
-/
def mappedComparisonEquivOfHom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    HomotopyEquiv ((F.mapHomologicalComplex (.down ℕ)).obj P.complex)
      ((F.mapHomologicalComplex (.down ℕ)).obj Q.complex) :=
  F.mapHomotopyEquiv (comparisonEquivOfHom P Q φ)

@[simp] theorem mappedComparisonEquivOfHom_hom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (mappedComparisonEquivOfHom P Q F φ).hom =
      (F.mapHomologicalComplex (.down ℕ)).map φ.hom := rfl

@[simp] theorem mappedComparisonEquivOfHom_inv (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (mappedComparisonEquivOfHom P Q F φ).inv =
      (F.mapHomologicalComplex (.down ℕ)).map (lift (𝟙 X) Q P) := rfl

variable {F} {G : C ⥤ D} [G.Additive]

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. For additive functors $F,G$ to a preadditive category
and $\tau:F\Rightarrow G$, the forward square is $\tau_QF_*(\phi)=G_*(\phi)\tau_P$.

Source: derived here.
-/
@[reassoc]
theorem comparisonEquivOfHom_coefficient_hom (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : F ⟶ G) :
    (mappedComparisonEquivOfHom P Q F φ).hom ≫
        (τ.mapHomologicalComplex (.down ℕ)).app Q.complex =
      (τ.mapHomologicalComplex (.down ℕ)).app P.complex ≫
        (mappedComparisonEquivOfHom P Q G φ).hom :=
  (τ.mapHomologicalComplex (.down ℕ)).naturality φ.hom

/-- Let $P,Q\to X$ be projective resolutions in an abelian category and $\phi:P\to Q$ augmented over
$1_X$, with homotopy equivalence $e_\phi$. For additive functors $F,G$ to a preadditive
category, $\tau:F\Rightarrow G$, and reverse identity lift $\lambda_{Q,P}$, the inverse square
is $\tau_PF_*(\lambda_{Q,P})=G_*(\lambda_{Q,P})\tau_Q$.

Source: derived here.
-/
@[reassoc]
theorem comparisonEquivOfHom_coefficient_inv (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : F ⟶ G) :
    (mappedComparisonEquivOfHom P Q F φ).inv ≫
        (τ.mapHomologicalComplex (.down ℕ)).app P.complex =
      (τ.mapHomologicalComplex (.down ℕ)).app Q.complex ≫
        (mappedComparisonEquivOfHom P Q G φ).inv :=
  (τ.mapHomologicalComplex (.down ℕ)).naturality (lift (𝟙 X) Q P)

end CategoryTheory.ProjectiveResolution
