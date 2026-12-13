/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.SequenceDiagram
public import MathlibExt.Algebra.Homology.SpectralObject.UnopSuccessor

/-!
# Opposite comparison for diagrams of full spectral sequences

For a supported diagram of spectral objects, reverse both its indexing category
and its spectral-object intervals. Its full spectral-sequence diagram is
naturally isomorphic to the opposite of the original diagram. The components
are the original full opposite comparison, with the same page number and bound.

The unop comparison has the corresponding form for opposite coefficients.
Both comparisons commute with arbitrary natural transformations of the original
diagrams; the transformations need not be invertible.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uC vC uI uK uJ vJ

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}
  {J : Type uJ} [Category.{vJ} J]

/-- The opposite diagram satisfies the reversed native support conditions
objectwise, using the support of the original diagram. -/
local instance oppositeDiagram_support (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    ∀ j, ((D.op ⋙ opFunctor (C := C) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (D.obj (Opposite.unop j)).op.HasSpectralSequence data.op
    infer_instance

/-- The full sequences of the reversed spectral-object diagram identify with
the opposite of its original full sequence diagram. The comparison uses the
same original objectwise opposite charts and successor-homology equations. -/
def opSpectralSequenceDiagramIso (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data] :
    spectralSequenceDiagram data.op (D.op ⋙ opFunctor (C := C) (I := I)) ≅
      (spectralSequenceDiagram data D).op ⋙
        CategoryTheory.SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀) :=
  NatIso.ofComponents
    (fun j => opSpectralSequenceIso data (D.obj (Opposite.unop j)))
    (by
      intro i j f
      change (opMap (D.map f.unop)).spectralSequenceMap data.op ≫
          (opSpectralSequenceIso data (D.obj (Opposite.unop j))).hom =
        (opSpectralSequenceIso data (D.obj (Opposite.unop i))).hom ≫
          CategoryTheory.SpectralSequence.opMap ((D.map f.unop).spectralSequenceMap data)
      exact opSpectralSequenceIso_naturality
        (data := data) (X := D.obj (Opposite.unop j)) (φ := D.map f.unop))

/-- At each diagram object and each page coordinate, the opposite diagram
comparison is exactly the original opposite page-object chart. -/
@[simp]
theorem opSpectralSequenceDiagramIso_hom_app_hom_f
    (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject C I) [∀ j, (D.obj j).HasSpectralSequence data]
    (j : Jᵒᵖ) (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (((opSpectralSequenceDiagramIso data D).hom.app j).hom r hr).f pq =
      (opSpectralSequencePageXIso data (D.obj (Opposite.unop j)) r hr pq).hom := rfl

/-- Opposite full-diagram comparison commutes with an arbitrary transformation
of supported spectral-object diagrams. The opposite transformation reverses
the source and target diagrams and retains every original component map. -/
@[reassoc]
theorem opSpectralSequenceDiagramIso_naturality
    (data : SpectralSequenceDataCore I c r₀)
    {D E : J ⥤ SpectralObject C I}
    [∀ j, (D.obj j).HasSpectralSequence data]
    [∀ j, (E.obj j).HasSpectralSequence data] (α : D ⟶ E) :
    spectralSequenceDiagramMap data.op
        (Functor.whiskerRight (NatTrans.op α) (opFunctor (C := C) (I := I))) ≫
          (opSpectralSequenceDiagramIso data D).hom =
      (opSpectralSequenceDiagramIso data E).hom ≫
        Functor.whiskerRight (NatTrans.op (spectralSequenceDiagramMap data α))
          (CategoryTheory.SpectralSequence.opFunctor (C := C) (c := c) (r₀ := r₀)) := by
  apply NatTrans.ext
  funext j
  change (opMap (α.app (Opposite.unop j))).spectralSequenceMap data.op ≫
      (opSpectralSequenceIso data (D.obj (Opposite.unop j))).hom =
    (opSpectralSequenceIso data (E.obj (Opposite.unop j))).hom ≫
      CategoryTheory.SpectralSequence.opMap
        ((α.app (Opposite.unop j)).spectralSequenceMap data)
  exact opSpectralSequenceIso_naturality
    (data := data) (X := D.obj (Opposite.unop j)) (φ := α.app (Opposite.unop j))

/-- The unop diagram satisfies the reversed native support conditions,
obtained from the original opposite-coefficient diagram. -/
local instance unopDiagram_support (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject Cᵒᵖ I) [∀ j, (D.obj j).HasSpectralSequence data] :
    ∀ j, ((D.op ⋙ unopFunctor (C := C) (I := I)).obj j).HasSpectralSequence data.op :=
  fun j => by
    change (D.obj (Opposite.unop j)).unop.HasSpectralSequence data.op
    infer_instance

/-- The full sequences of an unop spectral-object diagram identify with the
unop of its original full sequence diagram, using the original unop charts. -/
def unopSpectralSequenceDiagramIso (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject Cᵒᵖ I) [∀ j, (D.obj j).HasSpectralSequence data] :
    spectralSequenceDiagram data.op (D.op ⋙ unopFunctor (C := C) (I := I)) ≅
      (spectralSequenceDiagram data D).op ⋙
        CategoryTheory.SpectralSequence.unopFunctor (C := C) (c := c) (r₀ := r₀) :=
  NatIso.ofComponents
    (fun j => unopSpectralSequenceIso data (D.obj (Opposite.unop j)))
    (by
      intro i j f
      change (unopMap (D.map f.unop)).spectralSequenceMap data.op ≫
          (unopSpectralSequenceIso data (D.obj (Opposite.unop j))).hom =
        (unopSpectralSequenceIso data (D.obj (Opposite.unop i))).hom ≫
          CategoryTheory.SpectralSequence.unopMap ((D.map f.unop).spectralSequenceMap data)
      exact unopSpectralSequenceIso_naturality
        (data := data) (X := D.obj (Opposite.unop j)) (φ := D.map f.unop))

/-- Each page coordinate of the unop diagram comparison is the original
unop page-object chart at the same diagram object and page bound. -/
@[simp]
theorem unopSpectralSequenceDiagramIso_hom_app_hom_f
    (data : SpectralSequenceDataCore I c r₀)
    (D : J ⥤ SpectralObject Cᵒᵖ I) [∀ j, (D.obj j).HasSpectralSequence data]
    (j : Jᵒᵖ) (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (((unopSpectralSequenceDiagramIso data D).hom.app j).hom r hr).f pq =
      (unopSpectralSequencePageXIso data (D.obj (Opposite.unop j)) r hr pq).hom := rfl

/-- Unop full-diagram comparison commutes with every transformation of the
original supported diagrams, without requiring invertible component maps. -/
@[reassoc]
theorem unopSpectralSequenceDiagramIso_naturality
    (data : SpectralSequenceDataCore I c r₀)
    {D E : J ⥤ SpectralObject Cᵒᵖ I}
    [∀ j, (D.obj j).HasSpectralSequence data]
    [∀ j, (E.obj j).HasSpectralSequence data] (α : D ⟶ E) :
    spectralSequenceDiagramMap data.op
        (Functor.whiskerRight (NatTrans.op α) (unopFunctor (C := C) (I := I))) ≫
          (unopSpectralSequenceDiagramIso data D).hom =
      (unopSpectralSequenceDiagramIso data E).hom ≫
        Functor.whiskerRight (NatTrans.op (spectralSequenceDiagramMap data α))
          (CategoryTheory.SpectralSequence.unopFunctor (C := C) (c := c) (r₀ := r₀)) := by
  apply NatTrans.ext
  funext j
  change (unopMap (α.app (Opposite.unop j))).spectralSequenceMap data.op ≫
      (unopSpectralSequenceIso data (D.obj (Opposite.unop j))).hom =
    (unopSpectralSequenceIso data (E.obj (Opposite.unop j))).hom ≫
      CategoryTheory.SpectralSequence.unopMap
        ((α.app (Opposite.unop j)).spectralSequenceMap data)
  exact unopSpectralSequenceIso_naturality
    (data := data) (X := D.obj (Opposite.unop j)) (φ := α.app (Opposite.unop j))

end CategoryTheory.Abelian.SpectralObject
