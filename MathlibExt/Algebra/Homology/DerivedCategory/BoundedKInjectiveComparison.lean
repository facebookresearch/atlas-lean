/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalUnderModelCohomology

/-!
# A bounded injective model and the actual functorial K-injective model

For a complex whose cohomology vanishes below `b`, the native injective-resolution
existence theorem applies to its actual smart truncation `K.truncGE b`. The composite
of the truncation projection and that resolution augmentation is a quasi-isomorphism.
The resulting termwise-injective complex lies in degrees at least `b`, so native
bounded injectivity proves that it is K-injective.

The comparison to the actual functorial K-injective resolution retains the two
augmentations up to homotopy. It is obtained from the native bijection of homotopy
classes into the target K-injective complex. It is a quasi-isomorphism between
K-injective complexes and hence a homotopy equivalence. The comparison is natural
up to homotopy, even when the two input complexes use different lower bounds.
An additive coefficient functor transports this homotopy equivalence and its
literal augmentation and naturality equations without an exactness assumption.

The comparison existence and uniqueness proofs use the existing native-API consumer
`CanonicalUnderModelCohomology`; its source proof constructs the map by
`CochainComplex.IsKInjective.Qh_map_bijective`, rather than supplying an outcome iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]

private abbrev truncationPlus (K : CochainComplex C ℤ) (b : ℤ) : CochainComplex.Plus C :=
  ⟨K.truncGE b, ⟨b, inferInstance⟩⟩

private def nativeBoundedInjectives (K : CochainComplex C ℤ) (b : ℤ) :
    CochainComplex.Plus (InjectiveObject C) :=
  (CochainComplex.Plus.exists_quasiIso_injective (truncationPlus K b) b).choose

private theorem nativeBoundedInjectives_isStrictlyGE (K : CochainComplex C ℤ) (b : ℤ) :
    (nativeBoundedInjectives K b).obj.IsStrictlyGE b :=
  (CochainComplex.Plus.exists_quasiIso_injective
    (truncationPlus K b) b).choose_spec.choose

private def nativeBoundedTruncationAugmentation (K : CochainComplex C ℤ) (b : ℤ) :
    truncationPlus K b ⟶
      (InjectiveObject.ι C).mapCochainComplexPlus.obj (nativeBoundedInjectives K b) :=
  (CochainComplex.Plus.exists_quasiIso_injective
    (truncationPlus K b) b).choose_spec.choose_spec.choose

private theorem nativeBoundedTruncationAugmentation_quasiIso
    (K : CochainComplex C ℤ) (b : ℤ) :
    CochainComplex.Plus.quasiIso C (nativeBoundedTruncationAugmentation K b) :=
  (CochainComplex.Plus.exists_quasiIso_injective
    (truncationPlus K b) b).choose_spec.choose_spec.choose_spec

/-- The actual native injective complex obtained from the smart lower truncation. -/
def nativeBoundedInjectiveModel (K : CochainComplex C ℤ) (b : ℤ) : CochainComplex C ℤ :=
  ((InjectiveObject.ι C).mapCochainComplexPlus.obj (nativeBoundedInjectives K b)).obj

instance nativeBoundedInjectiveModel_isStrictlyGE (K : CochainComplex C ℤ) (b : ℤ) :
    (nativeBoundedInjectiveModel K b).IsStrictlyGE b := by
  letI := nativeBoundedInjectives_isStrictlyGE K b
  change CochainComplex.IsStrictlyGE
    (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj
      (nativeBoundedInjectives K b).obj) b
  infer_instance

instance nativeBoundedInjectiveModel_X_injective
    (K : CochainComplex C ℤ) (b n : ℤ) :
    Injective ((nativeBoundedInjectiveModel K b).X n) :=
  inferInstanceAs (Injective ((nativeBoundedInjectives K b).obj.X n).obj)

instance nativeBoundedInjectiveModel_isKInjective (K : CochainComplex C ℤ) (b : ℤ) :
    (nativeBoundedInjectiveModel K b).IsKInjective :=
  CochainComplex.isKInjective_of_injective _ b

/-- The literal map from the original complex: smart projection, then native augmentation. -/
def nativeBoundedInjectiveModelUnit (K : CochainComplex C ℤ) (b : ℤ) :
    K ⟶ nativeBoundedInjectiveModel K b :=
  K.πTruncGE b ≫ (nativeBoundedTruncationAugmentation K b).hom

instance nativeBoundedInjectiveModelUnit_quasiIso
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    QuasiIso (nativeBoundedInjectiveModelUnit K b) := by
  haveI : QuasiIso (nativeBoundedTruncationAugmentation K b).hom :=
    nativeBoundedTruncationAugmentation_quasiIso K b
  dsimp only [nativeBoundedInjectiveModelUnit]
  infer_instance

section Comparison

variable [HasDerivedCategory.{wC} C]

local notation "q" => HomotopyCategory.quotient C (.up ℤ)

/-- The comparison between the actual bounded models over an original input map. -/
def nativeBoundedInjectiveModelMap
    {K K' : CochainComplex C ℤ} (f : K ⟶ K') (b b' : ℤ) [K.IsGE b] [K'.IsGE b'] :
    nativeBoundedInjectiveModel K b ⟶ nativeBoundedInjectiveModel K' b' :=
  (Functor.canonicalModelComparison_exists f
    (nativeBoundedInjectiveModelUnit K b) (nativeBoundedInjectiveModelUnit K' b')).choose

/-- The chosen model map retains the actual input map and both augmentations. -/
def nativeBoundedInjectiveModelMap_unitHomotopy
    {K K' : CochainComplex C ℤ} (f : K ⟶ K') (b b' : ℤ) [K.IsGE b] [K'.IsGE b'] :
    Homotopy (nativeBoundedInjectiveModelUnit K b ≫ nativeBoundedInjectiveModelMap f b b')
      (f ≫ nativeBoundedInjectiveModelUnit K' b') :=
  Classical.choice ((Functor.canonicalModelComparison_exists f
    (nativeBoundedInjectiveModelUnit K b)
    (nativeBoundedInjectiveModelUnit K' b')).choose_spec)

@[reassoc]
theorem nativeBoundedInjectiveModelMap_unit
    {K K' : CochainComplex C ℤ} (f : K ⟶ K') (b b' : ℤ) [K.IsGE b] [K'.IsGE b'] :
    q.map (nativeBoundedInjectiveModelUnit K b) ≫
        q.map (nativeBoundedInjectiveModelMap f b b') =
      q.map f ≫ q.map (nativeBoundedInjectiveModelUnit K' b') := by
  simpa only [Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _
    (nativeBoundedInjectiveModelMap_unitHomotopy f b b')

variable [IsGrothendieckAbelian.{wG} C]

local notation "J" => CochainComplex.kInjectiveResolutionFunctor C
local notation "η" => CochainComplex.kInjectiveResolutionInclusion C

/-- The literal map to the actual `FunctorialKInjectiveResolution` model. -/
def nativeBoundedToFunctorialKInjective (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    nativeBoundedInjectiveModel K b ⟶ J.obj K :=
  (Functor.canonicalModelComparison_exists (𝟙 K)
    (nativeBoundedInjectiveModelUnit K b) (η.app K)).choose

/-- Both actual model augmentations agree up to the earned comparison homotopy. -/
def nativeBoundedToFunctorialKInjective_unitHomotopy
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    Homotopy (nativeBoundedInjectiveModelUnit K b ≫ nativeBoundedToFunctorialKInjective K b)
      (η.app K) := by
  simpa only [Category.id_comp] using Classical.choice
    ((Functor.canonicalModelComparison_exists (𝟙 K)
      (nativeBoundedInjectiveModelUnit K b) (η.app K)).choose_spec)

@[reassoc]
theorem nativeBoundedToFunctorialKInjective_unit
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    q.map (nativeBoundedInjectiveModelUnit K b) ≫
        q.map (nativeBoundedToFunctorialKInjective K b) = q.map (η.app K) := by
  simpa only [Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _
    (nativeBoundedToFunctorialKInjective_unitHomotopy K b)

instance nativeBoundedToFunctorialKInjective_quasiIso
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    QuasiIso (nativeBoundedToFunctorialKInjective K b) := by
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  rw [← HomologicalComplex.quasiIsoAt_iff_comp_left
      (nativeBoundedInjectiveModelUnit K b), HomologicalComplex.quasiIsoAt_iff,
    (nativeBoundedToFunctorialKInjective_unitHomotopy K b).homologyMap_eq n]
  infer_instance

/-- Native K-injectivity converts the actual comparison QI into a homotopy equivalence. -/
theorem nativeBoundedToFunctorialKInjective_homotopyEquivalence
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    HomologicalComplex.homotopyEquivalences C (.up ℤ)
      (nativeBoundedToFunctorialKInjective K b) :=
  (CochainComplex.IsKInjective.quasiIso_iff _).1 inferInstance

/-- A native homotopy equivalence whose forward map is the actual comparison. -/
def nativeBoundedToFunctorialKInjectiveEquiv
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    HomotopyEquiv (nativeBoundedInjectiveModel K b) (J.obj K) :=
  (nativeBoundedToFunctorialKInjective_homotopyEquivalence K b).choose

@[simp]
theorem nativeBoundedToFunctorialKInjectiveEquiv_hom
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    (nativeBoundedToFunctorialKInjectiveEquiv K b).hom =
      nativeBoundedToFunctorialKInjective K b :=
  (nativeBoundedToFunctorialKInjective_homotopyEquivalence K b).choose_spec

/-- The actual comparison square is homotopy-commutative for any two lower bounds. -/
theorem nativeBoundedToFunctorialKInjective_naturalityHomotopy
    {K K' : CochainComplex C ℤ} (f : K ⟶ K') (b b' : ℤ) [K.IsGE b] [K'.IsGE b'] :
    Nonempty (Homotopy (nativeBoundedToFunctorialKInjective K b ≫ J.map f)
      (nativeBoundedInjectiveModelMap f b b' ≫ nativeBoundedToFunctorialKInjective K' b')) := by
  have hη : q.map (η.app K) ≫ q.map (J.map f) = q.map f ≫ q.map (η.app K') := by
    simpa only [Functor.id_map, Functor.map_comp] using congrArg q.map (η.naturality f).symm
  have hleft : q.map (nativeBoundedInjectiveModelUnit K b ≫
      (nativeBoundedToFunctorialKInjective K b ≫ J.map f)) = q.map (f ≫ η.app K') := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc,
      nativeBoundedToFunctorialKInjective_unit, hη, Functor.map_comp]
  have hright : q.map (nativeBoundedInjectiveModelUnit K b ≫
      (nativeBoundedInjectiveModelMap f b b' ≫
        nativeBoundedToFunctorialKInjective K' b')) = q.map (f ≫ η.app K') := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc,
      nativeBoundedInjectiveModelMap_unit, Category.assoc,
      nativeBoundedToFunctorialKInjective_unit, Functor.map_comp]
  exact Functor.canonicalModelComparisons_homotopic_of_augmentation_homotopies
    (nativeBoundedInjectiveModelUnit K b) (f ≫ η.app K')
    (nativeBoundedToFunctorialKInjective K b ≫ J.map f)
    (nativeBoundedInjectiveModelMap f b b' ≫ nativeBoundedToFunctorialKInjective K' b')
    (HomotopyCategory.homotopyOfEq _ _ hleft)
    (HomotopyCategory.homotopyOfEq _ _ hright)

@[reassoc]
theorem nativeBoundedToFunctorialKInjective_naturality
    {K K' : CochainComplex C ℤ} (f : K ⟶ K') (b b' : ℤ) [K.IsGE b] [K'.IsGE b'] :
    q.map (nativeBoundedToFunctorialKInjective K b) ≫ q.map (J.map f) =
      q.map (nativeBoundedInjectiveModelMap f b b') ≫
        q.map (nativeBoundedToFunctorialKInjective K' b') := by
  obtain ⟨h⟩ := nativeBoundedToFunctorialKInjective_naturalityHomotopy f b b'
  simpa only [Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _ h

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

local notation "Fc" => F.mapHomologicalComplex (.up ℤ)

/-- Additivity preserves the earned comparison homotopy equivalence. -/
theorem nativeBoundedToFunctorialKInjective_coefficientHomotopyEquivalence
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    HomologicalComplex.homotopyEquivalences D (.up ℤ)
      (Fc.map (nativeBoundedToFunctorialKInjective K b)) :=
  F.homotopyEquivalences_mapHomologicalComplex_map _
    (nativeBoundedToFunctorialKInjective_homotopyEquivalence K b)

instance nativeBoundedToFunctorialKInjective_coefficientQuasiIso
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] :
    QuasiIso (Fc.map (nativeBoundedToFunctorialKInjective K b)) :=
  HomologicalComplex.homotopyEquivalences_le_quasiIso _ _ _
    (nativeBoundedToFunctorialKInjective_coefficientHomotopyEquivalence F K b)

/-- Coefficient cohomology comparison induced by the literal model map. -/
def nativeBoundedToFunctorialCoefficientHomologyIso
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (Fc.obj (nativeBoundedInjectiveModel K b)).homology n ≅ (Fc.obj (J.obj K)).homology n :=
  asIso (HomologicalComplex.homologyMap (Fc.map (nativeBoundedToFunctorialKInjective K b)) n)

/-- The original termwise coefficient augmentation is retained by the comparison. -/
@[reassoc]
theorem nativeBoundedToFunctorialCoefficientHomologyIso_unit
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map (nativeBoundedInjectiveModelUnit K b)) n ≫
        (nativeBoundedToFunctorialCoefficientHomologyIso F K b n).hom =
      HomologicalComplex.homologyMap (Fc.map (η.app K)) n := by
  change HomologicalComplex.homologyMap (Fc.map (nativeBoundedInjectiveModelUnit K b)) n ≫
    HomologicalComplex.homologyMap (Fc.map (nativeBoundedToFunctorialKInjective K b)) n = _
  rw [← HomologicalComplex.homologyMap_comp, ← Fc.map_comp]
  exact (F.mapHomotopy (nativeBoundedToFunctorialKInjective_unitHomotopy K b)).homologyMap_eq n

/-- The actual coefficient comparison commutes with both original induced model maps. -/
@[reassoc]
theorem nativeBoundedToFunctorialCoefficientHomologyIso_naturality
    {K K' : CochainComplex C ℤ} (f : K ⟶ K') (b b' : ℤ) [K.IsGE b] [K'.IsGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap (Fc.map (nativeBoundedInjectiveModelMap f b b')) n ≫
        (nativeBoundedToFunctorialCoefficientHomologyIso F K' b' n).hom =
      (nativeBoundedToFunctorialCoefficientHomologyIso F K b n).hom ≫
        HomologicalComplex.homologyMap (Fc.map (J.map f)) n := by
  obtain ⟨h⟩ := nativeBoundedToFunctorialKInjective_naturalityHomotopy f b b'
  simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp,
    nativeBoundedToFunctorialCoefficientHomologyIso, asIso_hom] using
      ((F.mapHomotopy h).homologyMap_eq n).symm

end Coefficients

end Comparison

end CochainComplex
