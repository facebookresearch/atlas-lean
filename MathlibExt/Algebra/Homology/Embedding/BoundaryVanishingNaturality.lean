/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingComparison
public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingHomology

/-!
# Naturality of actual boundary-vanishing comparisons

The native inclusion and projection component maps are natural when the
two complexes satisfy the respective actual crossing-vanishing condition.
Their local homology comparisons are natural using only the conditions at
the selected image degree. No geometric closure is imposed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (e : c.Embedding d) [e.IsRelIff]
  {K L : HomologicalComplex C d} (f : K ⟶ L)

section ComplexMaps

variable [HasZeroObject C]

@[reassoc]
theorem stupidTruncMap_ιStupidTruncOfBoundaryVanishing_naturality
    (hK : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hL : ∀ j, e.BoundaryLE j → L.d (e.f j) (d.next (e.f j)) = 0) :
    stupidTruncMap f e ≫ ιStupidTruncOfBoundaryVanishing L e hL =
      ιStupidTruncOfBoundaryVanishing K e hK ≫ f := by
  classical
  ext i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    simp only [comp_f, ιStupidTruncOfBoundaryVanishing_f_image]
    exact stupidTruncMap_stupidTruncXIso_hom f e rfl
  · exact (K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)).eq_of_src _ _

@[reassoc]
theorem πStupidTruncOfBoundaryVanishing_stupidTruncMap_naturality
    (hK : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)
    (hL : ∀ j, e.BoundaryGE j → L.d (d.prev (e.f j)) (e.f j) = 0) :
    f ≫ πStupidTruncOfBoundaryVanishing L e hL =
      πStupidTruncOfBoundaryVanishing K e hK ≫ stupidTruncMap f e := by
  classical
  ext i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    simp only [comp_f, πStupidTruncOfBoundaryVanishing_f_image]
    apply (cancel_mono (L.stupidTruncXIso e (i := i) rfl).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [stupidTruncMap_stupidTruncXIso_hom f e rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact (L.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)).eq_of_tgt _ _

end ComplexMaps

section LocalHomology

variable (j : I) [K.HasHomology (e.f j)] [L.HasHomology (e.f j)]
  [(K.restriction e).HasHomology j] [(L.restriction e).HasHomology j]

@[reassoc]
theorem restrictionHomologyMapOfBoundaryVanishing_naturality
    (hK : e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0)
    (hL : e.BoundaryLE j → L.d (e.f j) (d.next (e.f j)) = 0) :
    homologyMap (restrictionMap f e) j ≫ restrictionHomologyMapOfBoundaryVanishing L e j hL =
      restrictionHomologyMapOfBoundaryVanishing K e j hK ≫ homologyMap f (e.f j) := by
  change ShortComplex.homologyMap ((shortComplexFunctor C c j).map (restrictionMap f e)) ≫
      ShortComplex.homologyMap (boundaryRestrictionSCMapOut L e j hL) =
    ShortComplex.homologyMap (boundaryRestrictionSCMapOut K e j hK) ≫
      ShortComplex.homologyMap ((shortComplexFunctor C d (e.f j)).map f)
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  apply ShortComplex.homologyMap_eq_of_τ₂_eq
  change (restrictionMap f e).f j ≫ (L.restrictionXIso e rfl).hom =
    (K.restrictionXIso e rfl).hom ≫ f.f (e.f j)
  simp [restrictionMap, restrictionXIso]

@[reassoc]
theorem restrictionHomologyInvOfBoundaryVanishing_naturality
    (hK : e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0)
    (hL : e.BoundaryGE j → L.d (d.prev (e.f j)) (e.f j) = 0) :
    homologyMap f (e.f j) ≫ restrictionHomologyInvOfBoundaryVanishing L e j hL =
      restrictionHomologyInvOfBoundaryVanishing K e j hK ≫ homologyMap (restrictionMap f e) j := by
  change ShortComplex.homologyMap ((shortComplexFunctor C d (e.f j)).map f) ≫
      ShortComplex.homologyMap (boundaryRestrictionSCMapIn L e j hL) =
    ShortComplex.homologyMap (boundaryRestrictionSCMapIn K e j hK) ≫
      ShortComplex.homologyMap ((shortComplexFunctor C c j).map (restrictionMap f e))
  rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
  apply ShortComplex.homologyMap_eq_of_τ₂_eq
  change f.f (e.f j) ≫ (L.restrictionXIso e rfl).inv =
    (K.restrictionXIso e rfl).inv ≫ (restrictionMap f e).f j
  simp [restrictionMap, restrictionXIso]

end LocalHomology

end HomologicalComplex
