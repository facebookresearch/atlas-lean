/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyOpcyclesImage
public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor

/-!
# Projective cycles and opcycles of homological complexes

For any complex shape, projective boundaries and homology imply projective cycles. Projective
homology and the outgoing differential image imply projective opcycles.

Both results follow from short exact sequences of these objects and their projective
splittings.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} (K : HomologicalComplex C c)

/-- The cycle object is projective when its boundaries and homology are projective. -/
theorem projective_cycles_of_projective_boundaries_homology (i : I)
    [Projective (K.boundaries i)] [Projective (K.homology i)] : Projective (K.cycles i) := by
  let S := ShortComplex.kernelSequence (K.homologyπ i)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact _) inferInstance inferInstance
  let s := hS.splittingOfProjective
  exact Projective.of_iso s.isoBinaryBiproduct.symm inferInstance

/-- The opcycle object is projective when its homology and outgoing differential image are
projective. -/
theorem projective_opcycles_of_projective_homology_outgoingImage (i : I)
    [Projective (K.homology i)] [Projective (Abelian.image (K.d i (c.next i)))] :
    Projective (K.opcycles i) := by
  let S := K.sc' (c.prev i) i (c.next i)
  letI : Projective S.homology :=
    Projective.of_iso (K.homologyIsoSc' (c.prev i) i (c.next i) rfl rfl) inferInstance
  letI : Projective (Abelian.image S.g) := by
    change Projective (Abelian.image (K.d i (c.next i)))
    infer_instance
  exact Projective.of_iso
    (K.opcyclesIsoSc' (c.prev i) i (c.next i) rfl rfl).symm
    (S.projective_opcycles_of_projective_homology_outgoingImage)

end HomologicalComplex

