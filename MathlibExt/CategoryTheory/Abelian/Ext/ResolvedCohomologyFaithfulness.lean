/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Faithfulness of actual resolved cohomology readers

For a K-projective source or K-injective target, the existing native
cohomology-to-derived shifted morphism reader is bijective. Smallness
comes from the specified derived-category universe through the native
localization criterion. No global enough-object condition or new
equivalence is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Localization

namespace CochainComplex.HomComplex.CohomologyClass

universe u v t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]
  (F G : CochainComplex C ℤ) (n : ℤ)

/-- The native reader is bijective for a provided K-projective source. -/
theorem toShiftedHom_bijective_of_isKProjective [F.IsKProjective] :
    Function.Bijective (toShiftedHom : CohomologyClass F G n → _) := by
  let W := HomologicalComplex.quasiIso C (.up ℤ)
  haveI : HasSmallLocalizedShiftedHom.{t} W ℤ F G :=
    (hasSmallLocalizedShiftedHom_iff W ℤ DerivedCategory.Q F G).2 (fun _ _ => by infer_instance)
  have he : (SmallShiftedHom.equiv W DerivedCategory.Q) ∘
      (toSmallShiftedHom.{t} (K := F) (L := G) (n := n)) =
        (toShiftedHom : CohomologyClass F G n → _) := by
    funext x
    obtain ⟨x, rfl⟩ := x.mk_surjective
    simpa only [W, Function.comp_apply, toShiftedHom_mk] using
      (equiv_toSmallShiftedHom_mk x)
  rw [← he]
  exact (SmallShiftedHom.equiv W DerivedCategory.Q).bijective.comp
    (bijective_toSmallShiftedHom_of_isKProjective.{t} F G n)

/-- The native reader is bijective for a provided K-injective target. -/
theorem toShiftedHom_bijective_of_isKInjective [G.IsKInjective] :
    Function.Bijective (toShiftedHom : CohomologyClass F G n → _) := by
  let W := HomologicalComplex.quasiIso C (.up ℤ)
  haveI : HasSmallLocalizedShiftedHom.{t} W ℤ F G :=
    (hasSmallLocalizedShiftedHom_iff W ℤ DerivedCategory.Q F G).2 (fun _ _ => by infer_instance)
  have he : (SmallShiftedHom.equiv W DerivedCategory.Q) ∘
      (toSmallShiftedHom.{t} (K := F) (L := G) (n := n)) =
        (toShiftedHom : CohomologyClass F G n → _) := by
    funext x
    obtain ⟨x, rfl⟩ := x.mk_surjective
    simpa only [W, Function.comp_apply, toShiftedHom_mk] using
      (equiv_toSmallShiftedHom_mk x)
  rw [← he]
  exact (SmallShiftedHom.equiv W DerivedCategory.Q).bijective.comp
    (bijective_toSmallShiftedHom_of_isKInjective.{t} F G n)

/-- The native reader is faithful for a provided K-projective source. -/
theorem toShiftedHom_injective_of_isKProjective [F.IsKProjective] :
    Function.Injective (toShiftedHom : CohomologyClass F G n → _) :=
  (toShiftedHom_bijective_of_isKProjective F G n).injective

/-- The native reader is faithful for a provided K-injective target. -/
theorem toShiftedHom_injective_of_isKInjective [G.IsKInjective] :
    Function.Injective (toShiftedHom : CohomologyClass F G n → _) :=
  (toShiftedHom_bijective_of_isKInjective F G n).injective

end CochainComplex.HomComplex.CohomologyClass
