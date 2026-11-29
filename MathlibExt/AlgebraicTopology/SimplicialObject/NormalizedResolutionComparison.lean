/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedProjectiveResolution
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Actual normalized maps and projective-resolution comparison

An augmented simplicial map induces its literal Moore chain map between the normalized
projective resolutions. This map is homotopic to the native projective-resolution lift of
the point map. The comparison uses augmentation naturality and the native uniqueness of
projective lifts. Neither preservation of the chosen extra degeneracies nor a comparison
square is an additional premise. Right and native left extra degeneracies are supported,
with independent source and target category universes.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicTopology

universe uC vC uD vD

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]
  {P Q : SimplicialObject.Augmented C} (f : P ⟶ Q)
  (hP : ∀ n : ℕ, Projective (P.left.obj (op (SimplexCategory.mk n))))
  (hQ : ∀ n : ℕ, Projective (Q.left.obj (op (SimplexCategory.mk n))))

/-- The actual Moore map intertwines the augmentations of the native-left factories. -/
@[reassoc]
theorem normalizedProjectiveResolutionOfExtraDegeneracy_map_comp_π
    (edP : ExtraDegeneracy (NormalizedAugmentation.mapped F P))
    (edQ : ExtraDegeneracy (NormalizedAugmentation.mapped F Q)) :
    (normalizedMooreComplex C).map f.left ≫
        (normalizedProjectiveResolutionOfExtraDegeneracy F Q hQ edQ).π =
      (normalizedProjectiveResolutionOfExtraDegeneracy F P hP edP).π ≫
        (ChainComplex.single₀ C).map f.right :=
  NormalizedAugmentation.augmentation_naturality f

/-- For right extra degeneracies, the literal Moore map is homotopic to the native lift of
the point map. The two augmentation squares are earned from the existing constructions. -/
def normalizedProjectiveResolutionLiftHomotopy
    (edP : RightExtraDegeneracy (NormalizedAugmentation.mapped F P))
    (edQ : RightExtraDegeneracy (NormalizedAugmentation.mapped F Q)) :
    _root_.Homotopy ((normalizedMooreComplex C).map f.left)
      (ProjectiveResolution.lift f.right
        (normalizedProjectiveResolution F P hP edP)
        (normalizedProjectiveResolution F Q hQ edQ)) :=
  ProjectiveResolution.liftHomotopy
    (P := normalizedProjectiveResolution F P hP edP)
    (Q := normalizedProjectiveResolution F Q hQ edQ) f.right
    ((normalizedMooreComplex C).map f.left)
    (ProjectiveResolution.lift f.right
      (normalizedProjectiveResolution F P hP edP) (normalizedProjectiveResolution F Q hQ edQ))
    (normalizedProjectiveResolution_map_comp_π F f hP hQ edP edQ)
    (ProjectiveResolution.lift_commutes f.right
      (normalizedProjectiveResolution F P hP edP) (normalizedProjectiveResolution F Q hQ edQ))

/-- For native left extra degeneracies, the actual normalized map is homotopic to the
native projective lift. No compatibility of the chosen contractions with f is needed. -/
def normalizedProjectiveResolutionOfExtraDegeneracyLiftHomotopy
    (edP : ExtraDegeneracy (NormalizedAugmentation.mapped F P))
    (edQ : ExtraDegeneracy (NormalizedAugmentation.mapped F Q)) :
    _root_.Homotopy ((normalizedMooreComplex C).map f.left)
      (ProjectiveResolution.lift f.right
        (normalizedProjectiveResolutionOfExtraDegeneracy F P hP edP)
        (normalizedProjectiveResolutionOfExtraDegeneracy F Q hQ edQ)) :=
  ProjectiveResolution.liftHomotopy
    (P := normalizedProjectiveResolutionOfExtraDegeneracy F P hP edP)
    (Q := normalizedProjectiveResolutionOfExtraDegeneracy F Q hQ edQ) f.right
    ((normalizedMooreComplex C).map f.left)
    (ProjectiveResolution.lift f.right
      (normalizedProjectiveResolutionOfExtraDegeneracy F P hP edP)
      (normalizedProjectiveResolutionOfExtraDegeneracy F Q hQ edQ))
    (normalizedProjectiveResolutionOfExtraDegeneracy_map_comp_π F f hP hQ edP edQ)
    (ProjectiveResolution.lift_commutes f.right
      (normalizedProjectiveResolutionOfExtraDegeneracy F P hP edP)
      (normalizedProjectiveResolutionOfExtraDegeneracy F Q hQ edQ))

/-- The right-extra-degeneracy normalized map and native lift induce the same homology map. -/
theorem normalizedProjectiveResolution_homologyMap_eq_lift
    (edP : RightExtraDegeneracy (NormalizedAugmentation.mapped F P))
    (edQ : RightExtraDegeneracy (NormalizedAugmentation.mapped F Q)) (n : ℕ) :
    HomologicalComplex.homologyMap ((normalizedMooreComplex C).map f.left) n =
      HomologicalComplex.homologyMap (ProjectiveResolution.lift f.right
        (normalizedProjectiveResolution F P hP edP)
        (normalizedProjectiveResolution F Q hQ edQ)) n :=
  (normalizedProjectiveResolutionLiftHomotopy F f hP hQ edP edQ).homologyMap_eq n

/-- The native-left normalized map and native projective lift have equal homology maps. -/
theorem normalizedProjectiveResolutionOfExtraDegeneracy_homologyMap_eq_lift
    (edP : ExtraDegeneracy (NormalizedAugmentation.mapped F P))
    (edQ : ExtraDegeneracy (NormalizedAugmentation.mapped F Q)) (n : ℕ) :
    HomologicalComplex.homologyMap ((normalizedMooreComplex C).map f.left) n =
      HomologicalComplex.homologyMap (ProjectiveResolution.lift f.right
        (normalizedProjectiveResolutionOfExtraDegeneracy F P hP edP)
        (normalizedProjectiveResolutionOfExtraDegeneracy F Q hQ edQ)) n :=
  (normalizedProjectiveResolutionOfExtraDegeneracyLiftHomotopy F f hP hQ edP edQ).homologyMap_eq n

end CategoryTheory.SimplicialObject.Augmented

end
