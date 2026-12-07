/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SBISequence
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Functors on SBI diagrams

A functor preserving zero morphisms acts on an SBI diagram, its morphisms, and natural
transformations between coefficient functors. The action retains all three maps and every
degree. Exactness transports when the functor preserves finite limits and finite colimits;
the connective boundary transports under the corresponding epimorphism preservation.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A]
  {C : Type u₂} [Category.{v₂} C]
  {E : Type u₃} [Category.{v₃} E]

section ZeroMorphisms

variable [HasZeroMorphisms A] [HasZeroMorphisms C] [HasZeroMorphisms E]

/-- Apply a zero-morphism-preserving functor to all objects and maps of an SBI diagram. -/
@[implicit_reducible]
def Functor.mapNatSBIDiagram (F : A ⥤ C) [F.PreservesZeroMorphisms] :
    NatSBIDiagram (A := A) ⥤ NatSBIDiagram (A := C) where
  obj D :=
    { H n := F.obj (D.H n)
      HC n := F.obj (D.HC n)
      I n := F.map (D.I n)
      S n := F.map (D.S n)
      B n := F.map (D.B n)
      S_comp_B n := by rw [← F.map_comp, D.S_comp_B, F.map_zero]
      B_comp_I n := by rw [← F.map_comp, D.B_comp_I, F.map_zero]
      I_comp_S n := by rw [← F.map_comp, D.I_comp_S, F.map_zero] }
  map f :=
    { hMap n := F.map (f.hMap n)
      hcMap n := F.map (f.hcMap n)
      I_naturality n := by rw [← F.map_comp, ← F.map_comp, f.I_naturality]
      S_naturality n := by rw [← F.map_comp, ← F.map_comp, f.S_naturality]
      B_naturality n := by rw [← F.map_comp, ← F.map_comp, f.B_naturality] }
  map_id D := by
    apply NatSBIDiagram.hom_ext <;> intro n
    · exact F.map_id (D.H n)
    · exact F.map_id (D.HC n)
  map_comp f g := by
    apply NatSBIDiagram.hom_ext <;> intro n
    · exact F.map_comp (f.hMap n) (g.hMap n)
    · exact F.map_comp (f.hcMap n) (g.hcMap n)

@[simp]
theorem Functor.mapNatSBIDiagram_obj_H (F : A ⥤ C) [F.PreservesZeroMorphisms]
    (D : NatSBIDiagram (A := A)) (n : ℕ) :
    ((F.mapNatSBIDiagram).obj D).H n = F.obj (D.H n) :=
  rfl

@[simp]
theorem Functor.mapNatSBIDiagram_obj_HC (F : A ⥤ C) [F.PreservesZeroMorphisms]
    (D : NatSBIDiagram (A := A)) (n : ℕ) :
    ((F.mapNatSBIDiagram).obj D).HC n = F.obj (D.HC n) :=
  rfl

@[simp]
theorem Functor.mapNatSBIDiagram_obj_B (F : A ⥤ C) [F.PreservesZeroMorphisms]
    (D : NatSBIDiagram (A := A)) (n : ℕ) :
    ((F.mapNatSBIDiagram).obj D).B n = F.map (D.B n) :=
  rfl

@[simp]
theorem Functor.mapNatSBIDiagram_map_hMap (F : A ⥤ C) [F.PreservesZeroMorphisms]
    {D D' : NatSBIDiagram (A := A)} (f : D ⟶ D') (n : ℕ) :
    ((F.mapNatSBIDiagram).map f).hMap n = F.map (f.hMap n) :=
  rfl

@[simp]
theorem Functor.mapNatSBIDiagram_map_hcMap (F : A ⥤ C) [F.PreservesZeroMorphisms]
    {D D' : NatSBIDiagram (A := A)} (f : D ⟶ D') (n : ℕ) :
    ((F.mapNatSBIDiagram).map f).hcMap n = F.map (f.hcMap n) :=
  rfl

/-- A natural transformation of coefficient functors commutes with all three SBI maps. -/
@[implicit_reducible]
def NatTrans.mapNatSBIDiagram {F G : A ⥤ C}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (α : F ⟶ G) :
    F.mapNatSBIDiagram ⟶ G.mapNatSBIDiagram where
  app D :=
    { hMap n := α.app (D.H n)
      hcMap n := α.app (D.HC n)
      I_naturality n := α.naturality (D.I n)
      S_naturality n := α.naturality (D.S n)
      B_naturality n := α.naturality (D.B n) }
  naturality D D' f := by
    apply NatSBIDiagram.hom_ext <;> intro n
    · exact α.naturality (f.hMap n)
    · exact α.naturality (f.hcMap n)

@[simp]
theorem NatTrans.mapNatSBIDiagram_app_hMap {F G : A ⥤ C}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (D : NatSBIDiagram (A := A)) (n : ℕ) :
    (α.mapNatSBIDiagram.app D).hMap n = α.app (D.H n) :=
  rfl

@[simp]
theorem NatTrans.mapNatSBIDiagram_app_hcMap {F G : A ⥤ C}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (D : NatSBIDiagram (A := A)) (n : ℕ) :
    (α.mapNatSBIDiagram.app D).hcMap n = α.app (D.HC n) :=
  rfl

@[simp]
theorem NatTrans.mapNatSBIDiagram_id (F : A ⥤ C) [F.PreservesZeroMorphisms] :
    (𝟙 F).mapNatSBIDiagram = 𝟙 F.mapNatSBIDiagram := by
  apply NatTrans.ext
  funext D
  apply NatSBIDiagram.hom_ext <;> intro n <;> rfl

@[simp]
theorem NatTrans.mapNatSBIDiagram_comp {F G H : A ⥤ C}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).mapNatSBIDiagram = α.mapNatSBIDiagram ≫ β.mapNatSBIDiagram := by
  apply NatTrans.ext
  funext D
  apply NatSBIDiagram.hom_ext <;> intro n <;> rfl

/-- A natural isomorphism of coefficient functors induces an SBI-diagram isomorphism. -/
@[implicit_reducible]
def NatIso.mapNatSBIDiagram {F G : A ⥤ C}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (e : F ≅ G) :
    F.mapNatSBIDiagram ≅ G.mapNatSBIDiagram where
  hom := e.hom.mapNatSBIDiagram
  inv := e.inv.mapNatSBIDiagram
  hom_inv_id := by
    rw [← NatTrans.mapNatSBIDiagram_comp, e.hom_inv_id, NatTrans.mapNatSBIDiagram_id]
  inv_hom_id := by
    rw [← NatTrans.mapNatSBIDiagram_comp, e.inv_hom_id, NatTrans.mapNatSBIDiagram_id]

/-- The action of the identity coefficient functor is naturally the identity. -/
@[implicit_reducible]
def Functor.mapNatSBIDiagramIdIso (A : Type u₁) [Category.{v₁} A]
    [HasZeroMorphisms A] :
    (𝟭 A).mapNatSBIDiagram ≅ 𝟭 (NatSBIDiagram (A := A)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro D D' f
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    apply NatSBIDiagram.hom_ext <;> intro n <;> rfl)

/-- The action respects a natural isomorphism identifying a composite coefficient functor. -/
@[implicit_reducible]
def Functor.mapNatSBIDiagramCompIso {F : A ⥤ C} {G : C ⥤ E} {H : A ⥤ E}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [H.PreservesZeroMorphisms]
    (e : F ⋙ G ≅ H) :
    F.mapNatSBIDiagram ⋙ G.mapNatSBIDiagram ≅ H.mapNatSBIDiagram :=
  e.mapNatSBIDiagram

end ZeroMorphisms

section Abelian

variable [Abelian A] [Abelian C]

/-- Exact coefficient functors preserve all three exact windows of an SBI diagram. -/
theorem NatSBIDiagram.Exact.mapFunctor {D : NatSBIDiagram (A := A)} (hD : D.Exact)
    (F : A ⥤ C) [F.PreservesZeroMorphisms]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] :
    ((F.mapNatSBIDiagram).obj D).Exact where
  exact_SB n := by
    change ((ShortComplex.mk (D.S n) (D.B n) (D.S_comp_B n)).map F).Exact
    exact (hD.exact_SB n).map F
  exact_BI n := by
    change ((ShortComplex.mk (D.B n) (D.I (n + 1)) (D.B_comp_I n)).map F).Exact
    exact (hD.exact_BI n).map F
  exact_IS n := by
    change ((ShortComplex.mk (D.I (n + 2)) (D.S n) (D.I_comp_S n)).map F).Exact
    exact (hD.exact_IS n).map F

/-- A functor preserving finite colimits retains the connective degree-one epimorphism;
every functor retains the degree-zero isomorphism. -/
theorem NatSBIDiagram.ConnectiveBoundary.mapFunctor {D : NatSBIDiagram (A := A)}
    (hD : D.ConnectiveBoundary) (F : A ⥤ C) [F.PreservesZeroMorphisms]
    [Limits.PreservesFiniteColimits F] :
    ((F.mapNatSBIDiagram).obj D).ConnectiveBoundary := by
  letI := hD.isIso_I_zero
  letI := hD.epi_I_one
  exact
    { isIso_I_zero := by change IsIso (F.map (D.I 0)); infer_instance
      epi_I_one := by change Epi (F.map (D.I 1)); infer_instance }

end Abelian

end CategoryTheory
