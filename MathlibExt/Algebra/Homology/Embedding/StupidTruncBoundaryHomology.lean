/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Homology at a stupid-truncation endpoint

When an incoming degree is omitted, the homology of the truncated complex at a retained degree
is the original cycle object. Dually, omitting an outgoing degree identifies the endpoint
homology with the original opcycle object.

These kernel and cokernel charts are natural in maps of the original complexes. When the
neighboring degrees are retained, the homology map of the inclusion or projection is an
isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K L : HomologicalComplex C c') (φ : K ⟶ L)
  (e : c.Embedding c') [e.IsRelIff]

section Inclusion

variable [e.IsTruncGE] {i : ι} {i' : ι'} (hi : e.f i = i')

include hi

/-- The stupid-truncation inclusion induces a cycle isomorphism in every retained degree. -/
theorem isIso_cyclesMap_ιStupidTrunc :
    IsIso (cyclesMap (K.ιStupidTrunc e) i') := by
  change IsIso (ShortComplex.cyclesMap
    ((shortComplexFunctor C c' i').map (K.ιStupidTrunc e)))
  apply ShortComplex.isIso_cyclesMap_of_isIso_of_mono'
  · exact K.isIso_ιStupidTrunc_f e hi
  · change Mono ((K.ιStupidTrunc e).f (c'.next i'))
    infer_instance

/-- The homology map of the inclusion is an isomorphism when the incoming degree is also
retained. -/
theorem isIso_homologyMap_ιStupidTrunc {j : ι}
    (hj : e.f j = c'.prev i') :
    IsIso (homologyMap (K.ιStupidTrunc e) i') := by
  change IsIso (ShortComplex.homologyMap
    ((shortComplexFunctor C c' i').map (K.ιStupidTrunc e)))
  apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
  · letI := K.isIso_ιStupidTrunc_f e hj
    change Epi ((K.ιStupidTrunc e).f (c'.prev i'))
    infer_instance
  · exact K.isIso_ιStupidTrunc_f e hi
  · change Mono ((K.ιStupidTrunc e).f (c'.next i'))
    infer_instance

/-- If the incoming degree is omitted, the endpoint homology is isomorphic to the original
cycles. -/
def stupidTruncHomologyCyclesIso (hprev : ∀ j, e.f j ≠ c'.prev i') :
    (K.stupidTrunc e).homology i' ≅ K.cycles i' :=
  let hzero : (K.stupidTrunc e).d (c'.prev i') i' = 0 :=
    (K.isZero_stupidTrunc_X e (c'.prev i') hprev).eq_of_src _ _
  letI := K.isIso_cyclesMap_ιStupidTrunc e hi
  ((K.stupidTrunc e).isoHomologyπ (c'.prev i') i' rfl hzero).symm ≪≫
    asIso (cyclesMap (K.ιStupidTrunc e) i')

@[reassoc (attr := simp)]
theorem homologyπ_stupidTruncHomologyCyclesIso
    (hprev : ∀ j, e.f j ≠ c'.prev i') :
    (K.stupidTrunc e).homologyπ i' ≫
      (K.stupidTruncHomologyCyclesIso e hi hprev).hom =
        cyclesMap (K.ιStupidTrunc e) i' := by
  simp [stupidTruncHomologyCyclesIso]

@[reassoc]
theorem stupidTruncHomologyCyclesIso_naturality
    (hprev : ∀ j, e.f j ≠ c'.prev i') :
    homologyMap (stupidTruncMap φ e) i' ≫
      (L.stupidTruncHomologyCyclesIso e hi hprev).hom =
        (K.stupidTruncHomologyCyclesIso e hi hprev).hom ≫ cyclesMap φ i' := by
  rw [← cancel_epi ((K.stupidTrunc e).homologyπ i')]
  simp only [assoc, homologyπ_naturality_assoc,
    homologyπ_stupidTruncHomologyCyclesIso,
    homologyπ_stupidTruncHomologyCyclesIso_assoc,
    ← cyclesMap_comp, ιStupidTrunc_naturality]

end Inclusion

section Projection

variable [e.IsTruncLE] {i : ι} {i' : ι'} (hi : e.f i = i')

include hi

/-- The stupid-truncation projection induces an opcycle isomorphism in every retained degree. -/
theorem isIso_opcyclesMap_πStupidTrunc :
    IsIso (opcyclesMap (K.πStupidTrunc e) i') := by
  change IsIso (ShortComplex.opcyclesMap
    ((shortComplexFunctor C c' i').map (K.πStupidTrunc e)))
  apply ShortComplex.isIso_opcyclesMap_of_isIso_of_epi'
  · exact K.isIso_πStupidTrunc_f e hi
  · change Epi ((K.πStupidTrunc e).f (c'.prev i'))
    infer_instance

/-- The homology map of the projection is an isomorphism when the outgoing degree is also
retained. -/
theorem isIso_homologyMap_πStupidTrunc {j : ι}
    (hj : e.f j = c'.next i') :
    IsIso (homologyMap (K.πStupidTrunc e) i') := by
  change IsIso (ShortComplex.homologyMap
    ((shortComplexFunctor C c' i').map (K.πStupidTrunc e)))
  apply ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono'
  · change Epi ((K.πStupidTrunc e).f (c'.prev i'))
    infer_instance
  · exact K.isIso_πStupidTrunc_f e hi
  · letI := K.isIso_πStupidTrunc_f e hj
    change Mono ((K.πStupidTrunc e).f (c'.next i'))
    infer_instance

/-- If the outgoing degree is omitted, the endpoint homology is isomorphic to the original
opcycles. -/
def stupidTruncHomologyOpcyclesIso (hnext : ∀ j, e.f j ≠ c'.next i') :
    (K.stupidTrunc e).homology i' ≅ K.opcycles i' :=
  let hzero : (K.stupidTrunc e).d i' (c'.next i') = 0 :=
    (K.isZero_stupidTrunc_X e (c'.next i') hnext).eq_of_tgt _ _
  letI := K.isIso_opcyclesMap_πStupidTrunc e hi
  (K.stupidTrunc e).isoHomologyι i' (c'.next i') rfl hzero ≪≫
    (asIso (opcyclesMap (K.πStupidTrunc e) i')).symm

@[reassoc (attr := simp)]
theorem stupidTruncHomologyOpcyclesIso_opcyclesMap
    (hnext : ∀ j, e.f j ≠ c'.next i') :
    (K.stupidTruncHomologyOpcyclesIso e hi hnext).hom ≫
      opcyclesMap (K.πStupidTrunc e) i' = (K.stupidTrunc e).homologyι i' := by
  simp [stupidTruncHomologyOpcyclesIso]

@[reassoc]
theorem stupidTruncHomologyOpcyclesIso_naturality
    (hnext : ∀ j, e.f j ≠ c'.next i') :
    homologyMap (stupidTruncMap φ e) i' ≫
      (L.stupidTruncHomologyOpcyclesIso e hi hnext).hom =
        (K.stupidTruncHomologyOpcyclesIso e hi hnext).hom ≫ opcyclesMap φ i' := by
  letI := L.isIso_opcyclesMap_πStupidTrunc e hi
  rw [← cancel_mono (opcyclesMap (L.πStupidTrunc e) i')]
  calc
    (homologyMap (stupidTruncMap φ e) i' ≫
        (L.stupidTruncHomologyOpcyclesIso e hi hnext).hom) ≫
        opcyclesMap (L.πStupidTrunc e) i' =
      homologyMap (stupidTruncMap φ e) i' ≫ (L.stupidTrunc e).homologyι i' := by
        simp only [assoc, stupidTruncHomologyOpcyclesIso_opcyclesMap]
    _ = (K.stupidTrunc e).homologyι i' ≫ opcyclesMap (stupidTruncMap φ e) i' :=
      homologyι_naturality _ _
    _ = (K.stupidTruncHomologyOpcyclesIso e hi hnext).hom ≫
        opcyclesMap (K.πStupidTrunc e) i' ≫ opcyclesMap (stupidTruncMap φ e) i' := by
      rw [← assoc, stupidTruncHomologyOpcyclesIso_opcyclesMap]
    _ = ((K.stupidTruncHomologyOpcyclesIso e hi hnext).hom ≫ opcyclesMap φ i') ≫
        opcyclesMap (L.πStupidTrunc e) i' := by
      simp only [assoc, ← opcyclesMap_comp, πStupidTrunc_naturality]

end Projection

end HomologicalComplex
