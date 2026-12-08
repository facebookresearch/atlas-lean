/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftExactFirstRetainedDegree
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedKInjectiveComparison

/-!
# Actual bounded-model vertical maps for a left-exact functor

The native bounded injective model is obtained from the actual smart
truncation and its native injective augmentation. Its unit is a
quasi-isomorphism. The original left-exact homology comparison followed
by the inverse unit-cohomology map therefore lands in the cohomology of
the original complex.

Naturality uses the actual bounded-model maps and their augmentation
homotopies. The target model of `τ≥n K` is supported in degrees at least
`n`, so its first-degree comparison is invertible. Applying the actual
model map of `K → τ≥n K` and this comparison gives exactly the original
bounded-model homology comparison. No target projectivity or comparison
isomorphism is supplied by the caller.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe uC vC wC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The actual bounded-model cohomology unit isomorphism of the original complex. -/
def nativeBoundedModelUnitHomologyIso (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    K.homology n ≅ (nativeBoundedInjectiveModel K b).homology n :=
  HomologicalComplex.isoOfQuasiIsoAt (nativeBoundedInjectiveModelUnit K b) n

/-- The genuine homology comparison on the actual bounded injective model,
read in the original complex's cohomology object. -/
def nativeBoundedLeftExactHomologyEdge (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (nativeBoundedInjectiveModel K b)).homology n ⟶
      F.obj (K.homology n) :=
  HomologicalComplex.leftExactHomologyEdge (ComplexShape.up ℤ) F
      (nativeBoundedInjectiveModel K b) n ≫
    F.map (nativeBoundedModelUnitHomologyIso K b n).inv

/-- The augmentation homotopy retains the actual inverse unit-cohomology maps. -/
theorem nativeBoundedModelMap_inverseUnitHomology
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    homologyMap (nativeBoundedInjectiveModelMap f b c) n ≫
        (nativeBoundedModelUnitHomologyIso L c n).inv =
      (nativeBoundedModelUnitHomologyIso K b n).inv ≫ homologyMap f n := by
  have h := (nativeBoundedInjectiveModelMap_unitHomotopy f b c).homologyMap_eq n
  simp only [homologyMap_comp] at h
  apply (cancel_epi (nativeBoundedModelUnitHomologyIso K b n).hom).mp
  calc
    _ = (homologyMap (nativeBoundedInjectiveModelUnit K b) n ≫
        homologyMap (nativeBoundedInjectiveModelMap f b c) n) ≫
          (nativeBoundedModelUnitHomologyIso L c n).inv := (Category.assoc _ _ _).symm
    _ = (homologyMap f n ≫ homologyMap (nativeBoundedInjectiveModelUnit L c) n) ≫
          (nativeBoundedModelUnitHomologyIso L c n).inv :=
      congrArg (fun g => g ≫ (nativeBoundedModelUnitHomologyIso L c n).inv) h
    _ = homologyMap f n := by
      simp only [Category.assoc, nativeBoundedModelUnitHomologyIso,
        IsIso.hom_inv_id, Category.comp_id]
    _ = (nativeBoundedModelUnitHomologyIso K b n).hom ≫
        ((nativeBoundedModelUnitHomologyIso K b n).inv ≫ homologyMap f n) := by
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The actual coefficient augmentation recovers the original forward homology map. -/
theorem nativeBoundedLeftExactHomologyEdge_unit
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeBoundedInjectiveModelUnit K b)) n ≫
      nativeBoundedLeftExactHomologyEdge F K b n =
    HomologicalComplex.leftExactHomologyEdge (ComplexShape.up ℤ) F K n := by
  rw [nativeBoundedLeftExactHomologyEdge, ← Category.assoc,
    HomologicalComplex.leftExactHomologyEdge_map_naturality]
  simp only [Category.assoc, ← F.map_comp, nativeBoundedModelUnitHomologyIso,
    IsIso.hom_inv_id, F.map_id, Category.comp_id]

/-- The bounded-model edge is natural in the actual original map, allowing different true lower bounds. -/
theorem nativeBoundedLeftExactHomologyEdge_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeBoundedInjectiveModelMap f b c)) n ≫ nativeBoundedLeftExactHomologyEdge F L c n =
      nativeBoundedLeftExactHomologyEdge F K b n ≫ F.map (homologyMap f n) := by
  rw [nativeBoundedLeftExactHomologyEdge, ← Category.assoc,
    HomologicalComplex.leftExactHomologyEdge_map_naturality, Category.assoc, ← F.map_comp,
    nativeBoundedModelMap_inverseUnitHomology, F.map_comp]
  rfl

/-- In the first retained degree, the actual bounded-model edge is invertible. -/
def nativeBoundedLeftExactFirstDegreeIso (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (nativeBoundedInjectiveModel K n)).homology n ≅
      F.obj (K.homology n) :=
  leftExactFirstRetainedDegreeIso F (nativeBoundedInjectiveModel K n) n ≪≫
    F.mapIso (nativeBoundedModelUnitHomologyIso K n n).symm

@[simp]
theorem nativeBoundedLeftExactFirstDegreeIso_hom
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    (nativeBoundedLeftExactFirstDegreeIso F K n).hom =
      nativeBoundedLeftExactHomologyEdge F K n n := rfl

/-- The actual coefficient unit in the first retained degree is an isomorphism,
without assuming the original coefficient functor preserves quasi-isomorphisms. -/
def nativeBoundedFirstDegreeCoefficientUnitIso
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (nativeBoundedInjectiveModel K n)).homology n := by
  letI := isIso_firstDegree_map_of_quasiIsoAt F n (nativeBoundedInjectiveModelUnit K n)
  exact asIso (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (nativeBoundedInjectiveModelUnit K n)) n)

theorem nativeBoundedFirstDegreeCoefficientUnitIso_normalization
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    (nativeBoundedFirstDegreeCoefficientUnitIso F K n).hom ≫
        (nativeBoundedLeftExactFirstDegreeIso F K n).hom =
      (leftExactFirstRetainedDegreeIso F K n).hom :=
  nativeBoundedLeftExactHomologyEdge_unit F K n n

/-- The actual bounded-model image of `K → τ≥n K`, followed by the earned first-degree
comparison of the target and the inverse retained-cohomology chart. -/
def nativeBoundedVerticalTruncationMap
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (nativeBoundedInjectiveModel K b)).homology n ⟶
      F.obj (K.homology n) :=
  homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (nativeBoundedInjectiveModelMap (K.πTruncGE n) b n)) n ≫
    (nativeBoundedLeftExactFirstDegreeIso F (K.truncGE n) n).hom ≫
      F.map (retainedTruncationHomologyIso K n).inv

/-- The vertical truncation formula is literally the original model homology comparison. -/
theorem nativeBoundedVerticalTruncationMap_eq_homologyComparison
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    nativeBoundedVerticalTruncationMap F K b n = nativeBoundedLeftExactHomologyEdge F K b n := by
  rw [nativeBoundedVerticalTruncationMap, nativeBoundedLeftExactFirstDegreeIso_hom,
    nativeBoundedLeftExactHomologyEdge_naturality]
  simp only [Category.assoc, ← F.map_comp, retainedTruncationHomologyIso,
    IsIso.hom_inv_id, F.map_id, Category.comp_id]

theorem nativeBoundedVerticalTruncationMap_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeBoundedInjectiveModelMap f b c)) n ≫ nativeBoundedVerticalTruncationMap F L c n =
      nativeBoundedVerticalTruncationMap F K b n ≫ F.map (homologyMap f n) := by
  rw [nativeBoundedVerticalTruncationMap_eq_homologyComparison,
    nativeBoundedVerticalTruncationMap_eq_homologyComparison]
  exact nativeBoundedLeftExactHomologyEdge_naturality F f b c n

/-- Changing a true lower bound changes only the actual comparison of models, not the resulting map. -/
theorem nativeBoundedVerticalTruncationMap_lowerBound_independent
    (K : CochainComplex C ℤ) (b c n : ℤ) [K.IsGE b] [K.IsGE c] :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (nativeBoundedInjectiveModelMap (𝟙 K) b c)) n ≫ nativeBoundedVerticalTruncationMap F K c n =
      nativeBoundedVerticalTruncationMap F K b n := by
  simpa only [homologyMap_id, F.map_id, Category.comp_id] using
    nativeBoundedVerticalTruncationMap_naturality F (𝟙 K) b c n

end CochainComplex
