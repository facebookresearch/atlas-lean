/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.FaithfulReflection
public import MathlibExtTest.Algebra.Homology.DerivedCategory.FinitePostnikovForgetTargetTests

/-!
# Reflecting a noninvertible full coefficient morphism

The residue-four class is nonzero after one coefficient-two action
and zero after two. Hence its full spectral-sequence endomorphism is
not invertible. Faithful integer forgetting reflects this obstruction;
the whole-sequence comparison carries it to the same transported spectral
object. All classes, readers and successor equations are retained.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.FinitePostnikovReflection

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory.FinitePostnikov
open MathlibExtTest.FinitePostnikovInteger
open MathlibExtTest.FinitePostnikovFullCoefficient
open MathlibExtTest.FinitePostnikovForgetTarget

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasDerivedCategory.{1} D := HasDerivedCategory.standard D
local instance : T.Additive := inferInstance
local instance : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Invertibility of the full morphism would make its nonzero
doubled residue class injectively detectable, contradicting the zero square. -/
theorem full_two_not_isIso : ¬ IsIso (full 2) := by
  intro h
  letI := h
  let P := CategoryTheory.SpectralSequence.pageFunctor D _ 2 2 (le_refl _)
  letI : IsIso ((full 2).hom 2) := inferInstanceAs (IsIso (P.map (full 2)))
  let E := HomologicalComplex.eval D _ (0, 0)
  letI : IsIso (((full 2).hom 2).f (0, 0)) :=
    inferInstanceAs (IsIso (E.map ((full 2).hom 2)))
  have hi : Function.Injective (((full 2).hom 2).f (0, 0)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hz : (((full 2).hom 2).f (0, 0)).hom
      ((((full 2).hom 2).f (0, 0)).hom pageClass) =
        (((full 2).hom 2).f (0, 0)).hom 0 :=
    full_two_twice_class_zero.trans ((((full 2).hom 2).f (0, 0)).hom.map_zero).symm
  exact full_two_class_ne_zero (hi hz)

/-- The faithful target transport reflects noninvertibility of
the same full coefficient morphism. -/
theorem mappedFull_two_not_isIso : ¬ IsIso (mappedFull 2) := by
  intro h
  apply full_two_not_isIso
  exact (Functor.isIso_mapSpectralSequenceHom_iff T (full 2)).mp h

/-- The whole-sequence comparison transfers the same
noninvertibility to the transported spectral object. -/
theorem targetFull_two_not_isIso : ¬ IsIso (targetFull 2) := by
  intro h
  letI := h
  let e := sequenceIso ≪≫ asIso (targetFull 2) ≪≫ sequenceIso.symm
  have he : e.hom = mappedFull 2 := by
    apply (cancel_mono sequenceIso.hom).1
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact (full_transport 2).symm
  apply mappedFull_two_not_isIso
  rw [← he]
  infer_instance

end MathlibExtTest.FinitePostnikovReflection
