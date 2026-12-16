/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCochainBaseRing

/-!
# Coefficients and augmentation endomorphism rings

Let $P_\bullet\to X$ be a projective resolution and $F:\mathcal C\to\mathcal D$
an additive functor preserving homology and projectives between abelian categories.
The augmentation ring map $b_P:\operatorname{End}(P)\to\operatorname{End}(X)$ satisfies
$b_{F(P)}(F_*(u))=F(b_P(u))$. Hence coefficient transport retains the intrinsic
endomorphism-ring correspondence of the homotopy model.

For two augmented identity comparisons $\phi:P\to Q$, $\psi:Q\to P$, componentwise
coefficient transport sends their literal conjugate $\phi u\psi$ to the conjugate
of $F_*(u)$ through $F_*(\phi),F_*(\psi)$. These statements hold for the original
chain maps and all ring powers.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesProjectiveObjects]
variable {X : C} (P Q : ProjectiveResolution X)

/-- Let $P\to X$ be a projective resolution and $F$ an additive functor preserving
homology and projectives between abelian categories. If $b_P$ denotes the augmentation
ring map and $F_*$ componentwise chain transport, then $b_{F(P)}(F_*(u))=F(b_P(u))$.

Source: derived here.
-/
theorem cochainBaseEndRingHom_mapFunctor (u : End P.complex) :
    cochainBaseEndRingHom (F.mapProjectiveResolution P)
        ((F.mapHomologicalComplex (.down ℕ)).mapEnd u) =
      F.mapEnd (cochainBaseEndRingHom P u) := by
  let a := homOfChainMap P P u.asHom
  let b := F.mapProjectiveResolutionHom a
  apply End.ext
  change chainBaseMap (F.mapProjectiveResolution P) (F.mapProjectiveResolution P)
      ((F.mapHomologicalComplex (.down ℕ)).map u.asHom) = F.map (chainBaseMap P P u.asHom)
  exact chainBaseMap_of_hom (F.mapProjectiveResolution P) (F.mapProjectiveResolution P) b

/-- For a projective resolution $P\to X$ and an additive coefficient functor $F$
preserving homology and projectives, the augmentation value of $F_*(u)^k$ is
$F(b_P(u)^k)$ for every natural $k$ and chain endomorphism $u$.

Source: derived here.
-/
theorem cochainBaseEndRingHom_mapFunctor_pow (u : End P.complex) (k : ℕ) :
    cochainBaseEndRingHom (F.mapProjectiveResolution P)
        (((F.mapHomologicalComplex (.down ℕ)).mapEnd u) ^ k) =
      F.mapEnd ((cochainBaseEndRingHom P u) ^ k) := by
  rw [(cochainBaseEndRingHom _).map_pow, cochainBaseEndRingHom_mapFunctor, map_pow]

/-- Let $P\to X$ be a projective resolution, $F$ an additive coefficient functor
preserving homology and projectives, and $q$ passage to homotopy classes. The intrinsic
ring reader of $q(F_*(u))$ is exactly $F(b_P(u))$.

Source: derived here.
-/
theorem resolutionEndRingEquiv_mapFunctor_quotient (u : End P.complex) :
    (resolutionEndRingEquiv (F.mapProjectiveResolution P)).symm
        ((HomotopyCategory.quotient D _).mapEnd
          ((F.mapHomologicalComplex (.down ℕ)).mapEnd u)) =
      F.mapEnd (cochainBaseEndRingHom P u) := by
  rw [← cochainBaseEndRingHom_factor, cochainBaseEndRingHom_mapFunctor]

/-- For a projective resolution $P\to X$ and an additive coefficient functor $F$
preserving homology and projectives, the class of $F_*(u)$ is the intrinsic homotopy-model
endomorphism associated with the object endomorphism $F(b_P(u))$.

Source: derived here.
-/
theorem resolutionEndRingEquiv_mapFunctor (u : End P.complex) :
    (HomotopyCategory.quotient D _).mapEnd
        ((F.mapHomologicalComplex (.down ℕ)).mapEnd u) =
      resolutionEndRingEquiv (F.mapProjectiveResolution P)
        (F.mapEnd (cochainBaseEndRingHom P u)) := by
  rw [← resolutionEndRingEquiv_mapFunctor_quotient]
  exact (Equiv.apply_symm_apply (resolutionEndRingEquiv _).toEquiv _).symm

/-- Let $P,Q\to X$ be projective resolutions, $\phi:P\to Q$ and $\psi:Q\to P$
augmented over identity, and $F$ an additive coefficient functor preserving homology
and projectives. Componentwise transport retains the literal conjugate
$F_*(\phi u\psi)=F_*(\phi)F_*(u)F_*(\psi)$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_mapFunctor
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u : End P.complex) :
    (F.mapHomologicalComplex (.down ℕ)).mapEnd
        (comparisonConjugateEndOfHoms P Q φ ψ u) =
      comparisonConjugateEndOfHoms (F.mapProjectiveResolution P) (F.mapProjectiveResolution Q)
        ((F.mapProjectiveResolutionHom φ).cast (F.map_id X))
        ((F.mapProjectiveResolutionHom ψ).cast (F.map_id X))
        ((F.mapHomologicalComplex (.down ℕ)).mapEnd u) := by
  apply End.ext
  change (F.mapHomologicalComplex (.down ℕ)).map (ψ.hom ≫ u.asHom ≫ φ.hom) =
    (F.mapHomologicalComplex (.down ℕ)).map ψ.hom ≫
      (F.mapHomologicalComplex (.down ℕ)).map u.asHom ≫
      (F.mapHomologicalComplex (.down ℕ)).map φ.hom
  rw [Functor.map_comp, Functor.map_comp]

/-- For projective resolutions $P,Q\to X$, augmented comparison maps and an additive
coefficient functor $F$ preserving homology and projectives, augmentation after
transported conjugation is $F(b_P(u))$.

Source: derived here.
-/
theorem comparisonConjugateEndOfHoms_mapFunctor_base
    (φ : ProjectiveResolution.Hom P Q (𝟙 X)) (ψ : ProjectiveResolution.Hom Q P (𝟙 X))
    (u : End P.complex) :
    cochainBaseEndRingHom (F.mapProjectiveResolution Q)
        ((F.mapHomologicalComplex (.down ℕ)).mapEnd
          (comparisonConjugateEndOfHoms P Q φ ψ u)) =
      F.mapEnd (cochainBaseEndRingHom P u) := by
  rw [cochainBaseEndRingHom_mapFunctor, comparisonConjugateEndOfHoms_base]

end CategoryTheory.ProjectiveResolution
