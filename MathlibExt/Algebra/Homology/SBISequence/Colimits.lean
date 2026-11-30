/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SBISequence
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functorial colimits of SBI diagrams

The ordinary and cyclic families of an SBI diagram can be transported by a
zero-preserving functor. A diagram of SBI diagrams can therefore be regarded as
one SBI diagram in a functor category, then mapped by the native colimit functor.
Its inclusion, periodicity and connecting maps are the colimits of the original
maps. The structure used throughout is the existing NatSBIDiagram.

Connected colimits of a constant SBI diagram are canonically that diagram.
Exactness transports through an earned SBI-diagram isomorphism. These statements
keep the indexing and coefficient-category universes independent. The native
colimit functor preserves zero morphisms because it is a left adjoint. Neither
addition on morphisms nor an abelian category is required by this assembly.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v u' v' j j'

namespace CategoryTheory.NatSBIDiagram

section ZeroPreservingTransport

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]

/-- A zero-preserving functor transports the actual I, S and B maps of an SBI diagram. -/
def mapFunctor (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    NatSBIDiagram (A := C) ⥤ NatSBIDiagram (A := D) where
  obj X :=
    { H n := F.obj (X.H n)
      HC n := F.obj (X.HC n)
      I n := F.map (X.I n)
      S n := F.map (X.S n)
      B n := F.map (X.B n)
      S_comp_B n := by rw [← F.map_comp, X.S_comp_B, F.map_zero]
      B_comp_I n := by rw [← F.map_comp, X.B_comp_I, F.map_zero]
      I_comp_S n := by rw [← F.map_comp, X.I_comp_S, F.map_zero] }
  map f :=
    { hMap n := F.map (f.hMap n)
      hcMap n := F.map (f.hcMap n)
      I_naturality n := by rw [← F.map_comp, ← F.map_comp, f.I_naturality]
      S_naturality n := by rw [← F.map_comp, ← F.map_comp, f.S_naturality]
      B_naturality n := by rw [← F.map_comp, ← F.map_comp, f.B_naturality] }
  map_id X := by
    apply hom_ext <;> intro n <;> exact F.map_id _
  map_comp f g := by
    apply hom_ext <;> intro n <;> exact F.map_comp _ _

@[simp]
theorem map_functor_obj_I (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (X : NatSBIDiagram (A := C)) (n : ℕ) :
    ((mapFunctor F).obj X).I n = F.map (X.I n) := rfl

@[simp]
theorem map_functor_obj_S (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (X : NatSBIDiagram (A := C)) (n : ℕ) :
    ((mapFunctor F).obj X).S n = F.map (X.S n) := rfl

@[simp]
theorem map_functor_obj_B (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (X : NatSBIDiagram (A := C)) (n : ℕ) :
    ((mapFunctor F).obj X).B n = F.map (X.B n) := rfl

end ZeroPreservingTransport

section IndexedDiagrams

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {J : Type j} [Category.{j'} J]

/-- The existing SBI diagram in the functor category whose components are the indexed families. -/
def indexingFunctor :
    (J ⥤ NatSBIDiagram (A := C)) ⥤ NatSBIDiagram (A := J ⥤ C) where
  obj K :=
    { H n := K ⋙ evalH n
      HC n := K ⋙ evalHC n
      I n :=
        { app j := (K.obj j).I n
          naturality f := ((K.map f).I_naturality n).symm }
      S n :=
        { app j := (K.obj j).S n
          naturality f := ((K.map f).S_naturality n).symm }
      B n :=
        { app j := (K.obj j).B n
          naturality f := ((K.map f).B_naturality n).symm }
      S_comp_B n := by ext j; exact (K.obj j).S_comp_B n
      B_comp_I n := by ext j; exact (K.obj j).B_comp_I n
      I_comp_S n := by ext j; exact (K.obj j).I_comp_S n }
  map τ :=
    { hMap n := Functor.whiskerRight τ (evalH n)
      hcMap n := Functor.whiskerRight τ (evalHC n)
      I_naturality n := by ext j; exact (τ.app j).I_naturality n
      S_naturality n := by ext j; exact (τ.app j).S_naturality n
      B_naturality n := by ext j; exact (τ.app j).B_naturality n }
  map_id K := by apply hom_ext <;> intro n <;> ext j <;> rfl
  map_comp τ σ := by apply hom_ext <;> intro n <;> ext j <;> rfl

end IndexedDiagrams

section Colimits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {J : Type j} [Category.{j'} J] [HasColimitsOfShape J C]

/-- Pointwise native colimits assemble the actual maps of indexed SBI diagrams. -/
def colimitFunctor : (J ⥤ NatSBIDiagram (A := C)) ⥤ NatSBIDiagram (A := C) := by
  letI : (colim (J := J) (C := C)).PreservesZeroMorphisms := by infer_instance
  exact indexingFunctor ⋙ mapFunctor (colim (J := J) (C := C))

/-- The SBI diagram with ordinary and cyclic terms the native colimits of those terms. -/
abbrev colimitDiagram (K : J ⥤ NatSBIDiagram (A := C)) : NatSBIDiagram (A := C) :=
  colimitFunctor.obj K

@[simp]
theorem colimit_diagram_H (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (colimitDiagram K).H n = Limits.colimit (K ⋙ evalH n) := rfl

@[simp]
theorem colimit_diagram_HC (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (colimitDiagram K).HC n = Limits.colimit (K ⋙ evalHC n) := rfl

/-- The native colimit injections form morphisms of SBI diagrams. -/
def ιColimit (K : J ⥤ NatSBIDiagram (A := C)) (j : J) : K.obj j ⟶ colimitDiagram K where
  hMap n := colimit.ι (K ⋙ evalH n) j
  hcMap n := colimit.ι (K ⋙ evalHC n) j
  I_naturality n := by
    exact (ι_colimMap ((indexingFunctor.obj K).I n) j).symm
  S_naturality n := by
    exact (ι_colimMap ((indexingFunctor.obj K).S n) j).symm
  B_naturality n := by
    exact (ι_colimMap ((indexingFunctor.obj K).B n) j).symm

/-- The colimit map follows each ordinary and cyclic component of an SBI-diagram transformation. -/
@[reassoc]
theorem ι_colimit_map {K L : J ⥤ NatSBIDiagram (A := C)} (τ : K ⟶ L) (j : J) :
    ιColimit K j ≫ colimitFunctor.map τ = τ.app j ≫ ιColimit L j := by
  apply hom_ext
  · intro n
    exact ι_colimMap (Functor.whiskerRight τ (evalH n)) j
  · intro n
    exact ι_colimMap (Functor.whiskerRight τ (evalHC n)) j

variable [IsConnected J]

private def constantObjectIso (X : C) :
    Limits.colimit ((Functor.const J).obj X) ≅ X :=
  colimit.isoColimitCocone ⟨constCocone J X, isColimitConstCocone J X⟩

private theorem constant_object_iso_leg (X : C) (j : J) :
    colimit.ι ((Functor.const J).obj X) j ≫ (constantObjectIso (J := J) X).hom = 𝟙 X :=
  colimit.isoColimitCocone_ι_hom
    (show ColimitCocone ((Functor.const J).obj X) from
      ⟨constCocone J X, isColimitConstCocone J X⟩) j

/-- A connected colimit of a constant SBI diagram is canonically that SBI diagram. -/
def constantColimitIso (X : NatSBIDiagram (A := C)) :
    colimitDiagram ((Functor.const J).obj X) ≅ X :=
  Hom.isoOfComponents
    (fun n => constantObjectIso (J := J) (X.H n))
    (fun n => constantObjectIso (J := J) (X.HC n))
    (fun n => by
      apply colimit.hom_ext
      intro j
      change colimit.ι ((Functor.const J).obj (X.H n)) j ≫
          colimMap ((indexingFunctor.obj ((Functor.const J).obj X)).I n) ≫
          (constantObjectIso (J := J) (X.HC n)).hom =
        colimit.ι ((Functor.const J).obj (X.H n)) j ≫
          (constantObjectIso (J := J) (X.H n)).hom ≫ X.I n
      rw [ι_colimMap_assoc, constant_object_iso_leg, constant_object_iso_leg,
        Category.comp_id, Category.id_comp])
    (fun n => by
      apply colimit.hom_ext
      intro j
      change colimit.ι ((Functor.const J).obj (X.HC (n + 2))) j ≫
          colimMap ((indexingFunctor.obj ((Functor.const J).obj X)).S n) ≫
          (constantObjectIso (J := J) (X.HC n)).hom =
        colimit.ι ((Functor.const J).obj (X.HC (n + 2))) j ≫
          (constantObjectIso (J := J) (X.HC (n + 2))).hom ≫ X.S n
      rw [ι_colimMap_assoc, constant_object_iso_leg, constant_object_iso_leg,
        Category.comp_id, Category.id_comp])
    (fun n => by
      apply colimit.hom_ext
      intro j
      change colimit.ι ((Functor.const J).obj (X.HC n)) j ≫
          colimMap ((indexingFunctor.obj ((Functor.const J).obj X)).B n) ≫
          (constantObjectIso (J := J) (X.H (n + 1))).hom =
        colimit.ι ((Functor.const J).obj (X.HC n)) j ≫
          (constantObjectIso (J := J) (X.HC n)).hom ≫ X.B n
      rw [ι_colimMap_assoc, constant_object_iso_leg, constant_object_iso_leg,
        Category.comp_id, Category.id_comp])

/-- Each constant-diagram stage injection followed by the connected comparison is the identity. -/
@[reassoc]
theorem ι_constant_colimit_iso (X : NatSBIDiagram (A := C)) (j : J) :
    ιColimit ((Functor.const J).obj X) j ≫ (constantColimitIso (J := J) X).hom = 𝟙 X := by
  apply hom_ext
  · intro n; exact constant_object_iso_leg (X.H n) j
  · intro n; exact constant_object_iso_leg (X.HC n) j

end Colimits

section Exactness

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Exactness transports along the actual I/S/B components of an SBI-diagram isomorphism. -/
theorem exact_of_iso {X Y : NatSBIDiagram (A := C)} (e : X ≅ Y) (hX : X.Exact) : Y.Exact where
  exact_SB n :=
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk ((evalHC (n + 2)).mapIso e) ((evalHC n).mapIso e)
        ((evalH (n + 1)).mapIso e) (e.hom.S_naturality n).symm
        (e.hom.B_naturality n).symm) (hX.exact_SB n)
  exact_BI n :=
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk ((evalHC n).mapIso e) ((evalH (n + 1)).mapIso e)
        ((evalHC (n + 1)).mapIso e) (e.hom.B_naturality n).symm
        (e.hom.I_naturality (n + 1)).symm) (hX.exact_BI n)
  exact_IS n :=
    ShortComplex.exact_of_iso
      (ShortComplex.isoMk ((evalH (n + 2)).mapIso e) ((evalHC (n + 2)).mapIso e)
        ((evalHC n).mapIso e) (e.hom.I_naturality (n + 2)).symm
        (e.hom.S_naturality n).symm) (hX.exact_IS n)

end Exactness

end CategoryTheory.NatSBIDiagram
