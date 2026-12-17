/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ResolvedCohomologyFaithfulness
public import MathlibExt.Algebra.Homology.HomComplex.CohomologyCompositionNaturality

/-!
# Actual quasi-isomorphisms in resolved Hom-complex cohomology

An actual target quasi-isomorphism induces a bijective cohomology map
from a K-projective source. Dually, an actual source quasi-isomorphism
induces a bijective map to a K-injective target. The existing native
derived reader and actual inverse derived image prove these identities.

The statements use only Abelian C and the supplied complex conditions.
Native standard derived-category existence is used inside the proofs;
no global enough-projectives/injectives or HasExt hypothesis is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CochainComplex.HomComplex.CohomologyClass

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {F F' G G' : CochainComplex C ℤ} (n : ℤ)

/-- An actual coefficient quasi-isomorphism induces a bijection from a K-projective source. -/
theorem postcompMap_bijective_of_isKProjective [F.IsKProjective] (f : G ⟶ G') [QuasiIso f] :
    Function.Bijective (postcompMap f : CohomologyClass F G n → CohomologyClass F G' n) := by
  letI := HasDerivedCategory.standard C
  have hF := toShiftedHom_bijective_of_isKProjective F G n
  have hF' := toShiftedHom_bijective_of_isKProjective F G' n
  constructor
  · intro x y h
    apply hF.injective
    have hs := congrArg toShiftedHom h
    rw [toShiftedHom_postcompMap, toShiftedHom_postcompMap] at hs
    exact (cancel_mono ((DerivedCategory.Q.map f)⟦n⟧')).1 hs
  · intro y
    obtain ⟨x, hx⟩ := hF.surjective (y.toShiftedHom ≫ inv ((DerivedCategory.Q.map f)⟦n⟧'))
    refine ⟨x, hF'.injective ?_⟩
    rw [toShiftedHom_postcompMap, hx, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- An actual source quasi-isomorphism induces a bijection to a K-injective target. -/
theorem precompMap_bijective_of_isKInjective [G.IsKInjective] (f : F ⟶ F') [QuasiIso f] :
    Function.Bijective (precompMap f : CohomologyClass F' G n → CohomologyClass F G n) := by
  letI := HasDerivedCategory.standard C
  have hG := toShiftedHom_bijective_of_isKInjective F G n
  have hG' := toShiftedHom_bijective_of_isKInjective F' G n
  constructor
  · intro x y h
    apply hG'.injective
    have hs := congrArg toShiftedHom h
    rw [toShiftedHom_precompMap, toShiftedHom_precompMap] at hs
    exact (cancel_epi (DerivedCategory.Q.map f)).1 hs
  · intro y
    obtain ⟨x, hx⟩ := hG'.surjective (inv (DerivedCategory.Q.map f) ≫ y.toShiftedHom)
    refine ⟨x, hG.injective ?_⟩
    rw [toShiftedHom_precompMap, hx, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end CochainComplex.HomComplex.CohomologyClass
