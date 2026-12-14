/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Actual maps of native Hom-complex cohomology classes

Precomposition and postcomposition of native cocycles preserve
coboundaries, so they descend to additive maps of the existing
cohomology-class quotient. These maps retain their original cocycle
representatives, identity and composition, and commute in both variables.
No new cohomology object or functor is defined.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {F G H K L : CochainComplex C ℤ} {n : ℤ}

/-- The native cocycle precomposition operation is additive. -/
def cocyclePrecompAddHom (f : F ⟶ G) : Cocycle G K n →+ Cocycle F K n where
  toFun z := z.precomp f
  map_zero' := by
    apply Cocycle.ext
    change (Cochain.ofHom f).comp (0 : Cochain G K n) (zero_add n) = 0
    exact Cochain.comp_zero _ _
  map_add' z z' := by
    apply Cocycle.ext
    change (Cochain.ofHom f).comp (z.1 + z'.1) (zero_add n) = _
    exact Cochain.comp_add _ _ _ _

/-- The native cocycle postcomposition operation is additive. -/
def cocyclePostcompAddHom (g : G ⟶ H) : Cocycle F G n →+ Cocycle F H n where
  toFun z := z.postcomp g
  map_zero' := by
    apply Cocycle.ext
    change (0 : Cochain F G n).comp (Cochain.ofHom g) (add_zero n) = 0
    exact Cochain.zero_comp _ _
  map_add' z z' := by
    apply Cocycle.ext
    change (z.1 + z'.1).comp (Cochain.ofHom g) (add_zero n) = _
    exact Cochain.add_comp _ _ _ _

namespace CohomologyClass

/-- Actual precomposition descends through the native coboundary quotient. -/
def precompMap (f : F ⟶ G) : CohomologyClass G K n →+ CohomologyClass F K n :=
  descAddMonoidHom ((mkAddMonoidHom F K n).comp (cocyclePrecompAddHom f)) (by
    rintro z ⟨m, hm, β, hβ⟩
    change mk (z.precomp f) = 0
    rw [mk_eq_zero_iff]
    refine ⟨m, hm, (Cochain.ofHom f).comp β (zero_add m), ?_⟩
    change δ m n ((Cochain.ofHom f).comp β (zero_add m)) =
      (Cochain.ofHom f).comp z.1 (zero_add n)
    rw [δ_ofHom_comp, hβ])

/-- Actual postcomposition descends through the same native coboundary quotient. -/
def postcompMap (g : G ⟶ H) : CohomologyClass F G n →+ CohomologyClass F H n :=
  descAddMonoidHom ((mkAddMonoidHom F H n).comp (cocyclePostcompAddHom g)) (by
    rintro z ⟨m, hm, β, hβ⟩
    change mk (z.postcomp g) = 0
    rw [mk_eq_zero_iff]
    refine ⟨m, hm, β.comp (Cochain.ofHom g) (add_zero m), ?_⟩
    change δ m n (β.comp (Cochain.ofHom g) (add_zero m)) =
      z.1.comp (Cochain.ofHom g) (add_zero n)
    rw [δ_comp_ofHom, hβ])

/-- Precomposition keeps the actual original native cocycle representative. -/
@[simp]
theorem precompMap_mk (f : F ⟶ G) (z : Cocycle G K n) :
    precompMap f (mk z) = mk (z.precomp f) := rfl

/-- Postcomposition keeps the actual original native cocycle representative. -/
@[simp]
theorem postcompMap_mk (g : G ⟶ H) (z : Cocycle F G n) :
    postcompMap g (mk z) = mk (z.postcomp g) := rfl

/-- The identity complex map acts as the identity on native cohomology classes. -/
@[simp]
theorem precompMap_id : precompMap (𝟙 F) = AddMonoidHom.id (CohomologyClass F K n) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [precompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (Cochain.ofHom (𝟙 F)).comp z.1 (zero_add n) = z.1
  exact Cochain.id_comp _

/-- Identity postcomposition retains the same native cohomology class. -/
@[simp]
theorem postcompMap_id : postcompMap (𝟙 G) = AddMonoidHom.id (CohomologyClass F G n) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := mk_surjective x
  rw [postcompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  change z.1.comp (Cochain.ofHom (𝟙 G)) (add_zero n) = z.1
  exact Cochain.comp_id _

/-- Precomposition acts in the contravariant order of the actual complex maps. -/
theorem precompMap_comp (f : F ⟶ G) (g : G ⟶ H) :
    (precompMap f).comp (precompMap g) =
      (precompMap (f ≫ g) : CohomologyClass H K n →+ CohomologyClass F K n) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp only [AddMonoidHom.comp_apply, precompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (Cochain.ofHom f).comp ((Cochain.ofHom g).comp z.1 (zero_add n)) (zero_add n) =
    (Cochain.ofHom (f ≫ g)).comp z.1 (zero_add n)
  rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain]

/-- Postcomposition acts in the covariant order of the actual complex maps. -/
theorem postcompMap_comp (g : G ⟶ H) (h : H ⟶ L) :
    (postcompMap h).comp (postcompMap g) =
      (postcompMap (g ≫ h) : CohomologyClass F G n →+ CohomologyClass F L n) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp only [AddMonoidHom.comp_apply, postcompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  change (z.1.comp (Cochain.ofHom g) (add_zero n)).comp (Cochain.ofHom h) (add_zero n) =
    z.1.comp (Cochain.ofHom (g ≫ h)) (add_zero n)
  rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_third_is_zero_cochain]

/-- The two actual variables commute on the same native cocycle quotient. -/
theorem precompMap_postcompMap (f : F ⟶ G) (g : H ⟶ L) :
    (postcompMap g).comp (precompMap f) =
      ((precompMap f).comp (postcompMap g) :
        CohomologyClass G H n →+ CohomologyClass F L n) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := mk_surjective x
  simp only [AddMonoidHom.comp_apply, precompMap_mk, postcompMap_mk]
  apply congrArg mk
  apply Cocycle.ext
  change ((Cochain.ofHom f).comp z.1 (zero_add n)).comp (Cochain.ofHom g) (add_zero n) =
    (Cochain.ofHom f).comp (z.1.comp (Cochain.ofHom g) (add_zero n)) (zero_add n)
  exact Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ _

end CohomologyClass

end CochainComplex.HomComplex
