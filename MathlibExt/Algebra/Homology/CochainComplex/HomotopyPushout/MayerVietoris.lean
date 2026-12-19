/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# The Mayer–Vietoris sequence of a signed-span cone

The native distinguished triangle of `X → Y ⊞ Z` gives six consecutive terms of the
Mayer–Vietoris long exact sequence in every integer degree. The boundary is the
actual shifted third map of the native cone triangle. Its source-summand component
has a minus sign. The canonical homotopy-category homology isomorphisms compare this
sequence with the literal homology objects of the complexes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ComposableArrows

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

/-- The native homological functor used for all integer degrees. -/
abbrev homologicalFunctor := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0

/-- The actual boundary on the literal cochain homology objects. -/
def boundary (n : ℤ) : (obj f g).homology n ⟶ X.homology (n + 1) :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
    (triangle f g).mor₃ n (n + 1) (by omega)

/-- Six consecutive terms of the actual distinguished-triangle homology sequence. -/
def sequence (n : ℤ) : ComposableArrows C 5 :=
  (homologicalFunctor (C := C)).homologySequenceComposableArrows₅
    (triangleh f g) n (n + 1) rfl

/-- The six-term sequence is exact, with no monomorphism or splitting premise. -/
theorem sequence_exact (n : ℤ) : (sequence f g n).Exact :=
  (homologicalFunctor (C := C)).homologySequenceComposableArrows₅_exact
    (triangleh f g) (triangleh_distinguished f g) n (n + 1) rfl

/-- The native connecting map agrees with the literal cochain boundary through
the canonical homology isomorphisms. -/
theorem native_boundary_eq (n : ℤ) :
    (homologicalFunctor (C := C)).homologySequenceδ (triangleh f g) n (n + 1) rfl =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app (obj f g) ≫
        boundary f g n ≫
          (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) (n + 1)).inv.app X := by
  simpa only [homologicalFunctor, boundary, triangleh] using
    CochainComplex.homologySequenceδ_quotient_mapTriangle_obj (triangle f g) n (n + 1) rfl

section Naturality

variable {X' Y' Z' : CochainComplex C ℤ} (f' : X' ⟶ Y') (g' : X' ⟶ Z')
  (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
  (hf : f ≫ b = a ≫ f') (hg : g ≫ c = a ≫ g')

/-- A strict map of spans gives the actual map of cone triangles. -/
def triangleMap : triangle f g ⟶ triangle f' g' :=
  mappingCone.triangleMap (signedSpanMap f g) (signedSpanMap f' g')
    a (targetMap b c) (signedSpanMap_targetMap f g f' g' a b c hf hg)

/-- The corresponding morphism of distinguished triangles in the homotopy category. -/
def trianglehMap : triangleh f g ⟶ triangleh f' g' :=
  (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.map
    (triangleMap f g f' g' a b c hf hg)

/-- The native Mayer–Vietoris boundaries commute with the map of spans. -/
theorem native_boundary_naturality (n : ℤ) :
    ((homologicalFunctor (C := C)).shift n).map
        (trianglehMap f g f' g' a b c hf hg).hom₃ ≫
        (homologicalFunctor (C := C)).homologySequenceδ (triangleh f' g') n (n + 1) rfl =
      (homologicalFunctor (C := C)).homologySequenceδ (triangleh f g) n (n + 1) rfl ≫
        ((homologicalFunctor (C := C)).shift (n + 1)).map
          (trianglehMap f g f' g' a b c hf hg).hom₁ :=
  (homologicalFunctor (C := C)).homologySequenceδ_naturality
    (trianglehMap f g f' g' a b c hf hg) n (n + 1) rfl

end Naturality

/-- On the shifted-source summand, the actual triangle boundary is negative
the canonical shift identification. -/
@[reassoc]
theorem source_component_boundary (n : ℤ) :
    (mappingCone.inl (signedSpanMap f g)).v (n + 1) n (by omega) ≫
      (triangle f g).mor₃.f n =
        -(X.shiftFunctorObjXIso 1 n (n + 1) (by omega)).inv :=
  mappingCone.inl_v_triangle_mor₃_f (signedSpanMap f g) (n + 1) n (by omega)

/-- The target summands have zero component under the actual triangle boundary. -/
@[reassoc (attr := simp)]
theorem target_component_boundary (n : ℤ) :
    (mappingCone.inr (signedSpanMap f g)).f n ≫ (triangle f g).mor₃.f n = 0 :=
  mappingCone.inr_f_triangle_mor₃_f (signedSpanMap f g) n

end CochainComplex.HomotopyPushout
