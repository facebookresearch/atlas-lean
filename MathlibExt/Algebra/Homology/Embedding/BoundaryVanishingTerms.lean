/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.BoundaryVanishingComparison
public import MathlibExt.Algebra.Homology.Embedding.SupportedRestrictionExtension

/-!
# Termwise properties of actual boundary-vanishing comparisons

The outgoing comparison is a monomorphism and the incoming comparison an
epimorphism using the original native component isomorphisms on the image
and zero terms outside it. An outgoing comparison is an object isomorphism
exactly when the ambient complex is strictly supported on the image.
These termwise statements impose no geometric closure.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff]

theorem isIso_ιStupidTruncOfBoundaryVanishing_f_image
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) (i : I) :
    IsIso ((ιStupidTruncOfBoundaryVanishing K e hout).f (e.f i)) := by
  rw [ιStupidTruncOfBoundaryVanishing_f_image]
  infer_instance

theorem isIso_πStupidTruncOfBoundaryVanishing_f_image
    (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) (i : I) :
    IsIso ((πStupidTruncOfBoundaryVanishing K e hin).f (e.f i)) := by
  rw [πStupidTruncOfBoundaryVanishing_f_image]
  infer_instance

theorem mono_ιStupidTruncOfBoundaryVanishing
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    Mono (ιStupidTruncOfBoundaryVanishing K e hout) := by
  classical
  apply mono_of_mono_f
  intro i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    haveI := isIso_ιStupidTruncOfBoundaryVanishing_f_image K e hout i
    infer_instance
  · exact ⟨fun _ _ _ =>
      (K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)).eq_of_tgt _ _⟩

theorem epi_πStupidTruncOfBoundaryVanishing
    (hin : ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) :
    Epi (πStupidTruncOfBoundaryVanishing K e hin) := by
  classical
  apply epi_of_epi_f
  intro i'
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    haveI := isIso_πStupidTruncOfBoundaryVanishing_f_image K e hin i
    infer_instance
  · exact ⟨fun _ _ _ =>
      (K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)).eq_of_src _ _⟩

theorem isIso_ιStupidTruncOfBoundaryVanishing_iff_supported
    (hout : ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) :
    IsIso (ιStupidTruncOfBoundaryVanishing K e hout) ↔ K.IsStrictlySupported e := by
  classical
  constructor
  · intro h
    letI := h
    exact isStrictlySupported_of_iso (asIso (ιStupidTruncOfBoundaryVanishing K e hout)) e
  · intro h
    letI := h
    have hcomponent : ∀ i', IsIso ((ιStupidTruncOfBoundaryVanishing K e hout).f i') := by
      intro i'
      by_cases hi : ∃ i, e.f i = i'
      · obtain ⟨i, rfl⟩ := hi
        exact isIso_ιStupidTruncOfBoundaryVanishing_f_image K e hout i
      · apply IsZero.isIso
        · exact K.isZero_stupidTrunc_X e i' (by simpa only [not_exists] using hi)
        · exact K.isZero_X_of_isStrictlySupported e i' (by simpa only [not_exists] using hi)
    letI : ∀ i', IsIso ((ιStupidTruncOfBoundaryVanishing K e hout).f i') := hcomponent
    exact Hom.isIso_of_components _

end HomologicalComplex
