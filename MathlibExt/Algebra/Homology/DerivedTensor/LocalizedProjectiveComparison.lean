/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.LocalizedTensorMaps
public import MathlibExt.Algebra.Homology.DerivedTensor.BoundedProjectiveComputation
public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleModelComparison

/-!
# Researcher comparisons from actual projective augmentations

Actual quasi-isomorphisms of K-projective complexes to the same target give a canonical
homotopy comparison by native derived lifting. Tensoring its actual homotopy equivalence,
then localizing, compares the full derived coefficient functors. The augmentation
characterization proves identity, composition and symmetry; no comparison-law input is stored.

Bounded-above projective data earn both K-projectivity and uniform K-flatness. Invariance in
the fixed projective model uses those actual comparison homotopies, including with unbounded
coefficients. It does not assume tensor exactness for every arbitrary acyclic flat complex.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor

open KFlatReplacement

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

/-- Canonical full-derived coefficient comparison from two actual projective augmentations. -/
def localizedProjectiveComparison {K K' A : Complex R}
    [K.IsKProjective] [K'.IsKProjective] [IsKFlat K] [IsKFlat K']
    (q : K ⟶ A) [QuasiIso q] (r : K' ⟶ A) [QuasiIso r] :
    localizedTensorLeft K ≅ localizedTensorLeft K' :=
  localizedTensorHomotopyEquivIso (projectiveAugmentationHomotopyEquiv q r)

/-- Canonical comparison with the same actual augmentation is the identity transformation. -/
theorem localizedProjectiveComparison_refl {K A : Complex R}
    [K.IsKProjective] [IsKFlat K] (q : K ⟶ A) [QuasiIso q] :
    (localizedProjectiveComparison q q).hom = 𝟙 (localizedTensorLeft K) := by
  have h := HomotopyCategory.homotopyOfEq
    (projectiveAugmentationHomotopyEquiv q q).hom (𝟙 K) (by
      rw [projectiveAugmentationHomotopyEquiv_hom_map,
        projectiveAugmentationHomotopyComparison_refl, Functor.map_id])
  change localizedTensorMap (projectiveAugmentationHomotopyEquiv q q).hom = _
  rw [localizedTensorMap_eq_of_homotopy h, localizedTensorMap_id]

/-- Canonical projective comparisons compose on the full derived category, by their actual
augmentation characterization and transported tensor homotopies. -/
theorem localizedProjectiveComparison_trans {K K' K'' A : Complex R}
    [K.IsKProjective] [K'.IsKProjective] [K''.IsKProjective]
    [IsKFlat K] [IsKFlat K'] [IsKFlat K'']
    (q : K ⟶ A) [QuasiIso q] (r : K' ⟶ A) [QuasiIso r]
    (s : K'' ⟶ A) [QuasiIso s] :
    (localizedProjectiveComparison q r).hom ≫ (localizedProjectiveComparison r s).hom =
      (localizedProjectiveComparison q s).hom := by
  have h := HomotopyCategory.homotopyOfEq
    ((projectiveAugmentationHomotopyEquiv q r).hom ≫
      (projectiveAugmentationHomotopyEquiv r s).hom)
    (projectiveAugmentationHomotopyEquiv q s).hom (by
      rw [Functor.map_comp, projectiveAugmentationHomotopyEquiv_hom_map,
        projectiveAugmentationHomotopyEquiv_hom_map,
        projectiveAugmentationHomotopyEquiv_hom_map,
        projectiveAugmentationHomotopyComparison_trans])
  change localizedTensorMap _ ≫ localizedTensorMap _ = localizedTensorMap _
  rw [← localizedTensorMap_comp, localizedTensorMap_eq_of_homotopy h]

/-- Reversing a canonical projective comparison gives its actual inverse. -/
theorem localizedProjectiveComparison_symm {K K' A : Complex R}
    [K.IsKProjective] [K'.IsKProjective] [IsKFlat K] [IsKFlat K']
    (q : K ⟶ A) [QuasiIso q] (r : K' ⟶ A) [QuasiIso r] :
    (localizedProjectiveComparison q r).inv = (localizedProjectiveComparison r q).hom := by
  apply (cancel_epi (localizedProjectiveComparison q r).hom).1
  rw [Iso.hom_inv_id, localizedProjectiveComparison_trans, localizedProjectiveComparison_refl]

/-- Bounded-above actual projective models of the same target yield canonically isomorphic
full-derived tensor functors. Both required predicates are earned from native bounds and
term projectivity; neither an output isomorphism nor a global replacement functor is given. -/
def boundedProjectiveLocalizedTensorComparison {K K' A : Complex R} (d d' : ℤ)
    [K.IsStrictlyLE d] [K'.IsStrictlyLE d']
    [∀ i : ℤ, Projective (K.X i)] [∀ i : ℤ, Projective (K'.X i)]
    (q : K ⟶ A) [QuasiIso q] (r : K' ⟶ A) [QuasiIso r] :
    boundedProjectiveLocalizedTensor K d ≅ boundedProjectiveLocalizedTensor K' d' := by
  letI := boundedProjective_uniform_isKFlat K d
  letI := boundedProjective_uniform_isKFlat K' d'
  letI : K.IsKProjective := CochainComplex.isKProjective_of_projective K d
  letI : K'.IsKProjective := CochainComplex.isKProjective_of_projective K' d'
  exact localizedProjectiveComparison q r

/-- On module coefficients, the full localized tensor for an actual projective resolution
agrees with the independently earned native module factory. -/
def projectiveLocalizedModuleComparison {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    moduleComplex (R := R) ⋙ DerivedCategory.Q ⋙
        boundedProjectiveLocalizedTensor Q.cochainComplex 0 ≅
      (moduleDerivedTensorFactory R).obj M := by
  letI := extendProjective_uniform_isKFlat Q.complex
  exact Functor.isoWhiskerLeft (moduleComplex (R := R))
    (localizedTensorComputation Q.cochainComplex) ≪≫ projectiveTensorToFactoryNatIso Q

end ModuleCat.DerivedTensor
