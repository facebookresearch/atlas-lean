/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonCoefficientTransport
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparisonConjugation
public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedResolutionCoefficientTransport

/-!
# Coefficient compatibility of comparison homotopies

Let $F$ be an additive functor preserving homology and projectives between abelian categories,
and let $\phi:P\to Q$ be an augmented comparison of resolutions of $X$ over $1_X$. The
comparison of $F(P)$ and $F(Q)$ has forward map $F_*(\phi)$. Its chosen reverse lift is
homotopic to $F_*(e_\phi^{-1})$. The induced homotopy-category isomorphism is the image of
$i_\phi:qP\cong qQ$. Coefficient transformations between such functors retain their chain-level
conjugation homotopies.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X : C} (P Q : ProjectiveResolution X)
variable (F : C ⥤ D) [F.Additive] [F.PreservesProjectiveObjects] [F.PreservesHomology]

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ augmented over identity, with homotopy
equivalence $e_\phi$, and $F$ an additive functor preserving homology and projectives between
abelian categories. Componentwise transport gives an augmented identity comparison
$F_*(\phi):F(P)\to F(Q)$.

Source: derived here.
-/
def mappedComparisonHom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    ProjectiveResolution.Hom (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
      (𝟙 (F.obj X)) :=
  (F.mapProjectiveResolutionHom φ).cast (F.map_id X)

@[simp] theorem mappedComparisonHom_hom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (mappedComparisonHom P Q F φ).hom = (F.mapHomologicalComplex (.down ℕ)).map φ.hom := rfl

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ augmented over identity, with homotopy
equivalence $e_\phi$, and $F$ an additive functor preserving homology and projectives between
abelian categories. The homotopy equivalence computed from $F_*(\phi)$ and the image of the
original comparison equivalence have the same forward map $F_*(\phi)$.

Source: derived here.
-/
theorem mappedComparison_native_hom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (comparisonEquivOfHom (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
      (mappedComparisonHom P Q F φ)).hom = (mappedComparisonEquivOfHom P Q F φ).hom := rfl

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ augmented over identity, with homotopy
equivalence $e_\phi$, and $F$ an additive functor preserving homology and projectives between
abelian categories. If $\lambda_{Q,P}$ is the source comparison reverse lift, then
$F_*(\lambda_{Q,P})$ is homotopic to the reverse identity lift between $F(Q)$ and $F(P)$.

Source: derived here.
-/
def mappedComparison_inverseHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    Homotopy (mappedComparisonEquivOfHom P Q F φ).inv
      (comparisonEquivOfHom (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
        (mappedComparisonHom P Q F φ)).inv := by
  let ψ := (F.mapProjectiveResolutionHom (liftHom (𝟙 X) Q P)).cast (F.map_id X)
  change Homotopy ((F.mapHomologicalComplex (.down ℕ)).map (lift (𝟙 X) Q P))
    (lift (𝟙 (F.obj X)) (F.mapProjectiveResolution Q) (F.mapProjectiveResolution P))
  exact liftHomotopy (𝟙 (F.obj X)) _ _ ψ.hom_comp_π
    (liftHom (𝟙 (F.obj X)) (F.mapProjectiveResolution Q)
      (F.mapProjectiveResolution P)).hom_comp_π

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ augmented over identity, with homotopy
equivalence $e_\phi$, and $F$ an additive functor preserving homology and projectives between
abelian categories. For $i_\phi:qP\cong qQ$, the induced homotopy-category functor sends
$i_\phi$ to $q(F_*(e_\phi))$, the isomorphism of the mapped homotopy equivalence.

Source: derived here.
-/
theorem mappedComparisonIsoOfHom (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    (F.mapHomotopyCategory (.down ℕ)).mapIso (comparisonIsoOfHom P Q φ) =
      HomotopyCategory.isoOfHomotopyEquiv (mappedComparisonEquivOfHom P Q F φ) := by
  apply Iso.ext
  change (F.mapHomotopyCategory (.down ℕ)).map
      ((HomotopyCategory.quotient C _).map φ.hom) =
    (HomotopyCategory.quotient D _).map ((F.mapHomologicalComplex (.down ℕ)).map φ.hom)
  exact mapHomotopyCategory_resolutionMap F φ.hom

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ augmented over identity, with homotopy
equivalence $e_\phi$, and $F$ an additive functor preserving homology and projectives between
abelian categories. The isomorphism computed from the augmented map $F_*(\phi)$ equals
$q(F_*(e_\phi))$, the isomorphism obtained by mapping the source homotopy equivalence.

Source: derived here.
-/
theorem mappedComparison_nativeIso (φ : ProjectiveResolution.Hom P Q (𝟙 X)) :
    comparisonIsoOfHom (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
        (mappedComparisonHom P Q F φ) =
      HomotopyCategory.isoOfHomotopyEquiv (mappedComparisonEquivOfHom P Q F φ) := by
  apply Iso.ext
  exact congrArg (HomotopyCategory.quotient D _).map (mappedComparison_native_hom P Q F φ)

variable {F} {G : C ⥤ D} [G.Additive] [G.PreservesProjectiveObjects] [G.PreservesHomology]

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ augmented over identity, with homotopy
equivalence $e_\phi$, and $F$ an additive functor preserving homology and projectives between
abelian categories. For another such functor $G$, a transformation $\tau:F\Rightarrow G$, and
the computed target comparison equivalences $\widetilde e_F,\widetilde e_G$, the componentwise
maps satisfy $\widetilde e_G\tau_P\widetilde e_F^{-1}\simeq\tau_Q$.

Source: derived here.
-/
def nativeMappedComparisonCoefficientHomotopy (φ : ProjectiveResolution.Hom P Q (𝟙 X))
    (τ : F ⟶ G) :
    Homotopy
      ((comparisonEquivOfHom (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
          (mappedComparisonHom P Q F φ)).inv ≫
        (NatTrans.mapProjectiveResolution P τ).hom ≫
        (comparisonEquivOfHom (G.mapProjectiveResolution P) (G.mapProjectiveResolution Q)
          (mappedComparisonHom P Q G φ)).hom)
      (NatTrans.mapProjectiveResolution Q τ).hom := by
  have h := (mappedComparison_inverseHomotopy P Q F φ).symm.compRight
    ((NatTrans.mapProjectiveResolution P τ).hom ≫
      (mappedComparisonEquivOfHom P Q G φ).hom)
  have hτ := comparisonCoefficientConjugateHomotopy P Q φ τ
  rw [mappedComparison_native_hom]
  change Homotopy
    ((comparisonEquivOfHom (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
        (mappedComparisonHom P Q F φ)).inv ≫
      (NatTrans.mapProjectiveResolution P τ).hom ≫
      (mappedComparisonEquivOfHom P Q G φ).hom) (NatTrans.mapProjectiveResolution Q τ).hom
  exact h.trans hτ

end CategoryTheory.ProjectiveResolution
