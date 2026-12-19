/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.NearCyclePullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Transport of the actual near-cycle pullback

The native pullback comparison sends a mapped witnessed near cycle to the
pullback of the actual mapped differential and inclusion. Preservation of
that particular cospan makes the comparison an isomorphism. Both original
legs, offset maps and coefficient maps are retained. Preservation of
cokernels, all limits, or exactness of the functor is not assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CochainComplex.DecreasingDiagram.PullbackModel

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasPullbacks C]
  {D : Type uD} [Category.{vD} D] (T : C ⥤ D)
  (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The pullback of the actual images of the differential and inclusion. -/
abbrev mappedObj (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] : D :=
  pullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))

abbrev mappedι (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :=
  pullback.fst (T.map (differential F p n)) (T.map (laterInclusion F p r n))

abbrev mappedWitness (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :=
  pullback.snd (T.map (differential F p n)) (T.map (laterInclusion F p r n))

/-- The existing native comparison of this particular pullback. -/
abbrev comparison (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :
    T.obj (obj F p r n) ⟶ mappedObj T F p r n :=
  pullbackComparison T (differential F p n) (laterInclusion F p r n)

@[reassoc (attr := simp)]
theorem comparison_ι (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :
    comparison T F p r n ≫ mappedι T F p r n = T.map (ι F p r n) :=
  pullbackComparison_comp_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_witness (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :
    comparison T F p r n ≫ mappedWitness T F p r n = T.map (witness F p r n) :=
  pullbackComparison_comp_snd _ _ _

/-- Preservation of just the actual cospan earns the native comparison Iso. -/
def comparisonIso (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [PreservesLimit (cospan (differential F p n) (laterInclusion F p r n)) T] :
    T.obj (obj F p r n) ≅ mappedObj T F p r n :=
  PreservesPullback.iso T (differential F p n) (laterInclusion F p r n)

@[simp]
theorem comparisonIso_hom (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [PreservesLimit (cospan (differential F p n) (laterInclusion F p r n)) T] :
    (comparisonIso T F p r n).hom = comparison T F p r n :=
  PreservesPullback.iso_hom _ _ _

@[reassoc (attr := simp)]
theorem comparisonIso_inv_ι (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [PreservesLimit (cospan (differential F p n) (laterInclusion F p r n)) T] :
    (comparisonIso T F p r n).inv ≫ T.map (ι F p r n) = mappedι T F p r n :=
  PreservesPullback.iso_inv_fst _ _ _

@[reassoc (attr := simp)]
theorem comparisonIso_inv_witness (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [PreservesLimit (cospan (differential F p n) (laterInclusion F p r n)) T] :
    (comparisonIso T F p r n).inv ≫ T.map (witness F p r n) = mappedWitness T F p r n :=
  PreservesPullback.iso_inv_snd _ _ _

/-- The map of the actual image pullbacks uses the images of the original three legs. -/
def mappedMap (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ)
    [HasPullback (T.map (differential F q n)) (T.map (laterInclusion F q s n))]
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :
    mappedObj T F q s n ⟶ mappedObj T F p r n :=
  pullback.map (T.map (differential F q n)) (T.map (laterInclusion F q s n))
    (T.map (differential F p n)) (T.map (laterInclusion F p r n))
    (T.map ((inclusion F p q hpq).f n))
    (T.map ((inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1)))
    (T.map ((inclusion F p q hpq).f (n + 1)))
    (by simpa only [T.map_comp] using T.congr_map ((inclusion F p q hpq).comm n (n + 1)).symm)
    (by simpa only [T.map_comp] using T.congr_map (later_square F p q r s hpq hcut n))

@[reassoc (attr := simp)]
theorem mappedMap_ι (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ)
    [HasPullback (T.map (differential F q n)) (T.map (laterInclusion F q s n))]
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :
    mappedMap T F p q r s hpq hcut n ≫ mappedι T F p r n =
      mappedι T F q s n ≫ T.map ((inclusion F p q hpq).f n) := by
  simp only [mappedMap, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem mappedMap_witness (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ)
    [HasPullback (T.map (differential F q n)) (T.map (laterInclusion F q s n))]
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :
    mappedMap T F p q r s hpq hcut n ≫ mappedWitness T F p r n =
      mappedWitness T F q s n ≫
        T.map ((inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f (n + 1)) := by
  simp only [mappedMap, pullback.map, pullback.lift_snd]

/-- Comparison is natural in the original offset and filtration maps. -/
theorem comparison_map (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ)
    [HasPullback (T.map (differential F q n)) (T.map (laterInclusion F q s n))]
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))] :
    T.map (map F p q r s hpq hcut n) ≫ comparison T F p r n =
      comparison T F q s n ≫ mappedMap T F p q r s hpq hcut n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, comparison_ι, mappedMap_ι, comparison_ι_assoc]
    rw [← T.map_comp, map_ι, T.map_comp]
  · simp only [Category.assoc, comparison_witness, mappedMap_witness,
      comparison_witness_assoc]
    rw [← T.map_comp, map_witness, T.map_comp]

variable {F} {G : ℤᵒᵖ ⥤ CochainComplex C ℤ}

/-- Actual coefficient maps induce maps of the image pullbacks. -/
def mappedCoefficientMap (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [HasPullback (T.map (differential G p n)) (T.map (laterInclusion G p r n))] :
    mappedObj T F p r n ⟶ mappedObj T G p r n :=
  pullback.map (T.map (differential F p n)) (T.map (laterInclusion F p r n))
    (T.map (differential G p n)) (T.map (laterInclusion G p r n))
    (T.map ((τ.app (op p)).f n)) (T.map ((τ.app (op (p + (r : ℤ)))).f (n + 1)))
    (T.map ((τ.app (op p)).f (n + 1)))
    (by simpa only [T.map_comp] using T.congr_map ((τ.app (op p)).comm n (n + 1)).symm)
    (by simpa only [T.map_comp] using T.congr_map (later_coefficient_square τ p r n))

@[reassoc (attr := simp)]
theorem mappedCoefficientMap_ι (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [HasPullback (T.map (differential G p n)) (T.map (laterInclusion G p r n))] :
    mappedCoefficientMap T τ p r n ≫ mappedι T G p r n =
      mappedι T F p r n ≫ T.map ((τ.app (op p)).f n) := by
  simp only [mappedCoefficientMap, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)]
theorem mappedCoefficientMap_witness (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [HasPullback (T.map (differential G p n)) (T.map (laterInclusion G p r n))] :
    mappedCoefficientMap T τ p r n ≫ mappedWitness T G p r n =
      mappedWitness T F p r n ≫ T.map ((τ.app (op (p + (r : ℤ)))).f (n + 1)) := by
  simp only [mappedCoefficientMap, pullback.map, pullback.lift_snd]

/-- The same native comparison commutes with the original coefficient maps. -/
theorem comparison_coefficient (τ : F ⟶ G) (p : ℤ) (r : ℕ) (n : ℤ)
    [HasPullback (T.map (differential F p n)) (T.map (laterInclusion F p r n))]
    [HasPullback (T.map (differential G p n)) (T.map (laterInclusion G p r n))] :
    T.map (coefficientMap τ p r n) ≫ comparison T G p r n =
      comparison T F p r n ≫ mappedCoefficientMap T τ p r n := by
  apply pullback.hom_ext
  · simp only [Category.assoc, comparison_ι, mappedCoefficientMap_ι, comparison_ι_assoc]
    rw [← T.map_comp, coefficientMap_ι, T.map_comp]
  · simp only [Category.assoc, comparison_witness, mappedCoefficientMap_witness,
      comparison_witness_assoc]
    rw [← T.map_comp, coefficientMap_witness, T.map_comp]

end CochainComplex.DecreasingDiagram.PullbackModel
