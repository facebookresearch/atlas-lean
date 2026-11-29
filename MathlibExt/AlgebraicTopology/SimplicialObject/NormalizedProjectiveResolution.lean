/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedAugmentation
public import MathlibExt.AlgebraicTopology.SimplicialObject.AugmentationQuasiIso
public import MathlibExt.Algebra.Homology.BisimplicialModule.Normalized
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Normalized projective resolutions detected after a conservative functor

Let C and D be abelian categories and F : C ⥤ D additive, homology preserving and conservative.
An augmented simplicial object P in C has a normalized chain augmentation N(P.left) → P.right[0].
If P has projective raw terms and its image under F has an extra degeneracy, this
augmentation gives a projective resolution of P.right.

Either the native left extra degeneracy or a terminal-face right extra degeneracy contracts
the alternating augmentation in D. Moore normalization
and the constant-point comparison give its normalized augmentation. The normalized homology
comparison and conservativity reflect its quasi-isomorphism to C. Projectivity follows from
the Moore retract in each raw degree. The augmentation in C may be nonsplit.

The category, morphism and object universes are independent. The construction uses the given
simplicial diagram and augmentation throughout, so maps of augmented diagrams induce the
actual normalized comparison maps between the resulting resolutions.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

universe uC vC uD vD

namespace AlgebraicTopology.DoldKan

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]

/-- An additive conservative functor preserving homology reflects quasi-isomorphisms of
normalized simplicial maps. The comparison uses the actual Moore inclusions and projections. -/
theorem quasiIso_normalizedMap_iff_of_preservesHomology
    {Y Z : SimplicialObject C} (f : Y ⟶ Z) :
    QuasiIso ((normalizedMooreComplex D).map (Functor.whiskerRight f F)) ↔
      QuasiIso ((normalizedMooreComplex C).map f) := by
  constructor
  · intro hf
    letI : QuasiIso ((normalizedMooreComplex D).map (Functor.whiskerRight f F)) := hf
    have hm : QuasiIso ((mappedNormalizedFunctor F).map f) := by
      rw [quasiIso_iff]
      intro i
      rw [quasiIsoAt_iff_isIso_homologyMap]
      change IsIso ((mappedNormalizedFunctor F ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) i).map f)
      apply (NatIso.isIso_map_iff (mappedNormalizedHomologyNatIso F i) f).mpr
      change IsIso (HomologicalComplex.homologyMap
        ((normalizedMooreComplex D).map (Functor.whiskerRight f F)) i)
      infer_instance
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
      ((normalizedMooreComplex C).map f) F).mp hm
  · exact quasiIso_normalizedMap_of_preservesHomology F f

end AlgebraicTopology.DoldKan

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.ReflectsIsomorphisms]

private theorem normalizedAugmentation_quasiIso_of_mapped_alternatingAugmentation
    (P : SimplicialObject.Augmented C)
    (hE : QuasiIso (AlternatingFaceMapComplex.ε.app (NormalizedAugmentation.mapped F P))) :
    QuasiIso (NormalizedAugmentation.augmentation P) := by
  let Q := NormalizedAugmentation.mapped F P
  have hI : QuasiIso (inclusionOfMooreComplexMap Q.left) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := Q.left)).quasiIso_hom
  have hQ : QuasiIso (NormalizedAugmentation.augmentation Q) := by
    dsimp only [NormalizedAugmentation.augmentation]
    exact quasiIso_comp _ _ (hφ := hI) (hφ' := hE)
  have hQN := NormalizedAugmentation.normalizationMap_quasiIso Q hQ
  let N : SimplicialObject D ⥤ ChainComplex D ℕ := normalizedMooreComplex D
  have hcomp : NormalizedAugmentation.normalizationMap Q =
      N.map (Functor.whiskerRight P.hom F) ≫
        N.map (NormalizedAugmentation.constantMapIso F P.right).hom := by
    dsimp only [NormalizedAugmentation.normalizationMap]
    exact (congrArg (fun g => N.map g) (NormalizedAugmentation.mapped_hom F P)).trans
      (N.map_comp (Functor.whiskerRight P.hom F)
        (NormalizedAugmentation.constantMapIso F P.right).hom)
  letI : QuasiIso (N.map (NormalizedAugmentation.constantMapIso F P.right).hom) :=
    inferInstance
  letI : QuasiIso (N.map (Functor.whiskerRight P.hom F) ≫
      N.map (NormalizedAugmentation.constantMapIso F P.right).hom) := hcomp ▸ hQN
  have hFN : QuasiIso (N.map (Functor.whiskerRight P.hom F)) :=
    quasiIso_of_comp_right (N.map (Functor.whiskerRight P.hom F))
      (N.map (NormalizedAugmentation.constantMapIso F P.right).hom)
  have hPN : QuasiIso (NormalizedAugmentation.normalizationMap P) := by
    dsimp only [NormalizedAugmentation.normalizationMap]
    exact (DoldKan.quasiIso_normalizedMap_iff_of_preservesHomology F P.hom).mp hFN
  have hPoint : QuasiIso (NormalizedAugmentation.augmentation
      ((SimplicialObject.Augmented.const (C := C)).obj P.right)) :=
    NormalizedAugmentation.constant_quasiIso P.right
  have hWhole : QuasiIso (NormalizedAugmentation.normalizationMap P ≫
      NormalizedAugmentation.augmentation
        ((SimplicialObject.Augmented.const (C := C)).obj P.right)) :=
    quasiIso_comp _ _ (hφ := hPN) (hφ' := hPoint)
  exact (NormalizedAugmentation.factorization P) ▸ hWhole

/-- A right extra degeneracy after F earns a quasi-isomorphism of the original normalized
augmentation. Its contraction is required in D; the augmentation in C need not split. -/
theorem normalizedAugmentation_quasiIso_of_mapped_extraDegeneracy
    (P : SimplicialObject.Augmented C)
    (ed : RightExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    QuasiIso (NormalizedAugmentation.augmentation P) :=
  normalizedAugmentation_quasiIso_of_mapped_alternatingAugmentation F P
    ed.quasiIso_augmentation

/-- A native left extra degeneracy after F earns the quasi-isomorphism of the original
normalized augmentation. The native alternating contraction and conservative reflection are
used without changing the given bar diagram or its simplex operators. -/
theorem normalizedAugmentation_quasiIso_of_mapped_nativeExtraDegeneracy
    (P : SimplicialObject.Augmented C)
    (ed : ExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    QuasiIso (NormalizedAugmentation.augmentation P) :=
  normalizedAugmentation_quasiIso_of_mapped_alternatingAugmentation F P
    ed.homotopyEquiv.quasiIso_hom

/-- The projective resolution carried by the normalized given augmented simplicial diagram.
Raw degreewise projectivity and a right extra degeneracy after F determine all its fields. -/
def normalizedProjectiveResolution (P : SimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Projective (P.left.obj (Opposite.op (SimplexCategory.mk n))))
    (ed : RightExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    ProjectiveResolution P.right where
  complex := NormalizedAugmentation.complex P
  projective n := BisimplicialModule.normalizedDegree_projective C P.left hP n
  hasHomology n := inferInstance
  π := NormalizedAugmentation.augmentation P
  quasiIso := normalizedAugmentation_quasiIso_of_mapped_extraDegeneracy F P ed

/-- The normalized projective resolution from a native left extra degeneracy after F.
The raw terms are projective in C, while the extra degeneracy is required only in D. -/
def normalizedProjectiveResolutionOfExtraDegeneracy (P : SimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Projective (P.left.obj (Opposite.op (SimplexCategory.mk n))))
    (ed : ExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    ProjectiveResolution P.right where
  complex := NormalizedAugmentation.complex P
  projective n := BisimplicialModule.normalizedDegree_projective C P.left hP n
  hasHomology n := inferInstance
  π := NormalizedAugmentation.augmentation P
  quasiIso := normalizedAugmentation_quasiIso_of_mapped_nativeExtraDegeneracy F P ed

/-- The native-extra-degeneracy factory uses the actual Moore normalization of P. -/
@[simp]
theorem normalizedProjectiveResolutionOfExtraDegeneracy_complex
    (P : SimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Projective (P.left.obj (Opposite.op (SimplexCategory.mk n))))
    (ed : ExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    (normalizedProjectiveResolutionOfExtraDegeneracy F P hP ed).complex =
      (normalizedMooreComplex C).obj P.left := rfl

/-- The native-extra-degeneracy factory retains the given normalized augmentation. -/
@[simp]
theorem normalizedProjectiveResolutionOfExtraDegeneracy_π
    (P : SimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Projective (P.left.obj (Opposite.op (SimplexCategory.mk n))))
    (ed : ExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    (normalizedProjectiveResolutionOfExtraDegeneracy F P hP ed).π =
      NormalizedAugmentation.augmentation P := rfl

/-- The factory retains the original normalized Moore complex. -/
@[simp]
theorem normalizedProjectiveResolution_complex (P : SimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Projective (P.left.obj (Opposite.op (SimplexCategory.mk n))))
    (ed : RightExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    (normalizedProjectiveResolution F P hP ed).complex =
      (normalizedMooreComplex C).obj P.left := rfl

/-- The factory retains the given normalized augmentation. -/
@[simp]
theorem normalizedProjectiveResolution_π (P : SimplicialObject.Augmented C)
    (hP : ∀ n : ℕ, Projective (P.left.obj (Opposite.op (SimplexCategory.mk n))))
    (ed : RightExtraDegeneracy (NormalizedAugmentation.mapped F P)) :
    (normalizedProjectiveResolution F P hP ed).π =
      NormalizedAugmentation.augmentation P := rfl

/-- An augmented diagram map gives the actual normalized comparison of the constructed
resolutions. Its point component is the underlying map of augmentation targets. -/
theorem normalizedProjectiveResolution_map_comp_π
    {P Q : SimplicialObject.Augmented C} (f : P ⟶ Q)
    (hP : ∀ n : ℕ, Projective (P.left.obj (Opposite.op (SimplexCategory.mk n))))
    (hQ : ∀ n : ℕ, Projective (Q.left.obj (Opposite.op (SimplexCategory.mk n))))
    (edP : RightExtraDegeneracy (NormalizedAugmentation.mapped F P))
    (edQ : RightExtraDegeneracy (NormalizedAugmentation.mapped F Q)) :
    (normalizedMooreComplex C).map f.left ≫ (normalizedProjectiveResolution F Q hQ edQ).π =
      (normalizedProjectiveResolution F P hP edP).π ≫ (ChainComplex.single₀ C).map f.right :=
  NormalizedAugmentation.augmentation_naturality f

end CategoryTheory.SimplicialObject.Augmented

end
