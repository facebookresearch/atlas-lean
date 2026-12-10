/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.Basic
public import MathlibExt.Algebra.Homology.MixedComplex.TensorFunctor
public import Mathlib.Algebra.Homology.Additive

/-!
# Additive functors on mixed complexes

Apply an additive functor to the original chain complex and B operator.
The square-zero and mixed equations are mapped equations, not additional
transport data. Natural transformations act on every original degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- The original native chain image with its mapped mixed operator. -/
def mapMixedComplexObj (M : MixedComplex C) : MixedComplex D where
  underlying := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying
  B n := F.map (M.B n)
  B_sq n := by
    change F.map (M.B n) ≫ F.map (M.B (n + 1)) = 0
    rw [← F.map_comp, M.B_comp_B, F.map_zero]
  B_b_zero := by
    change F.map (M.B 0) ≫ F.map (M.underlying.d 1 0) = 0
    rw [← F.map_comp, M.B_zero_comp_d, F.map_zero]
  anticomm n := by
    change F.map (M.B (n + 1)) ≫ F.map (M.underlying.d (n + 2) (n + 1)) +
      F.map (M.underlying.d (n + 1) n) ≫ F.map (M.B n) = 0
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, M.B_comp_d_add_d_comp_B, F.map_zero]

@[simp] theorem mapMixedComplexObj_underlying (M : MixedComplex C) :
    (F.mapMixedComplexObj M).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj M.underlying := rfl

@[simp] theorem mapMixedComplexObj_B (M : MixedComplex C) (n : ℕ) :
    (F.mapMixedComplexObj M).B n = F.map (M.B n) := rfl

/-- The original native chain map is the mapped mixed morphism. -/
def mapMixedComplexMap {M N : MixedComplex C} (f : M ⟶ N) :
    F.mapMixedComplexObj M ⟶ F.mapMixedComplexObj N where
  underlying := (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying
  comm_B' n := by
    change F.map (f.underlying.f n) ≫ F.map (N.B n) =
      F.map (M.B n) ≫ F.map (f.underlying.f (n + 1))
    rw [← F.map_comp, ← F.map_comp, f.comm_B]

@[simp] theorem mapMixedComplexMap_underlying {M N : MixedComplex C} (f : M ⟶ N) :
    (F.mapMixedComplexMap f).underlying =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).map f.underlying := rfl

/-- Additive functors act on the existing native mixed-complex category. -/
def mapMixedComplex : MixedComplex C ⥤ MixedComplex D where
  obj := F.mapMixedComplexObj
  map := F.mapMixedComplexMap
  map_id M := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_id M.underlying
  map_comp f g := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_comp f.underlying g.underlying

@[simp] theorem mapMixedComplex_obj (M : MixedComplex C) :
    F.mapMixedComplex.obj M = F.mapMixedComplexObj M := rfl

@[simp] theorem mapMixedComplex_map {M N : MixedComplex C} (f : M ⟶ N) :
    F.mapMixedComplex.map f = F.mapMixedComplexMap f := rfl

/-- Forgetting B commutes with the native mapHomologicalComplex functor. -/
theorem mapMixedComplex_underlying :
    F.mapMixedComplex ⋙ MixedComplex.underlyingFunctor D =
      MixedComplex.underlyingFunctor C ⋙ F.mapHomologicalComplex (ComplexShape.down ℕ) := rfl

instance instMapMixedComplexAdditive : F.mapMixedComplex.Additive where
  map_add f g := by
    apply MixedComplex.hom_ext
    exact (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_add f.underlying g.underlying

instance instMapMixedComplexFaithful [F.Faithful] : F.mapMixedComplex.Faithful where
  map_injective h := by
    apply MixedComplex.hom_ext
    apply (F.mapHomologicalComplex (ComplexShape.down ℕ)).map_injective
    exact congrArg MixedComplex.Hom.underlying h

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] {F G H : C ⥤ D}
  [F.Additive] [G.Additive] [H.Additive]

/-- Natural transformations retain their actual component at each mixed degree. -/
def mapMixedComplex (α : F ⟶ G) : F.mapMixedComplex ⟶ G.mapMixedComplex where
  app M :=
    { underlying := (α.mapHomologicalComplex (ComplexShape.down ℕ)).app M.underlying
      comm_B' n := by
        change α.app (M.underlying.X n) ≫ G.map (M.B n) =
          F.map (M.B n) ≫ α.app (M.underlying.X (n + 1))
        exact (α.naturality (M.B n)).symm }
  naturality f := by
    apply MixedComplex.hom_ext
    exact NatTrans.mapHomologicalComplex_naturality α f.underlying

@[simp] theorem mapMixedComplex_app_underlying (α : F ⟶ G) (M : MixedComplex C) :
    (α.mapMixedComplex.app M).underlying =
      (α.mapHomologicalComplex (ComplexShape.down ℕ)).app M.underlying := rfl

@[simp] theorem mapMixedComplex_app_f (α : F ⟶ G) (M : MixedComplex C) (n : ℕ) :
    (α.mapMixedComplex.app M).underlying.f n = α.app (M.underlying.X n) := rfl

@[simp] theorem mapMixedComplex_id :
    (𝟙 F : F ⟶ F).mapMixedComplex = 𝟙 F.mapMixedComplex := by
  ext M
  apply MixedComplex.hom_ext
  exact congrArg (fun α => α.app M.underlying)
    (NatTrans.mapHomologicalComplex_id (F := F) (ComplexShape.down ℕ))

theorem mapMixedComplex_comp (α : F ⟶ G) (β : G ⟶ H) :
    (α ≫ β).mapMixedComplex = α.mapMixedComplex ≫ β.mapMixedComplex := by
  ext M
  apply MixedComplex.hom_ext
  exact congrArg (fun α => α.app M.underlying)
    (NatTrans.mapHomologicalComplex_comp (ComplexShape.down ℕ) α β)

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- A natural isomorphism acts on mixed complexes through its original
native components; both inverse mixed squares are naturality squares. -/
def mapMixedComplex (α : F ≅ G) : F.mapMixedComplex ≅ G.mapMixedComplex where
  hom := α.hom.mapMixedComplex
  inv := α.inv.mapMixedComplex
  hom_inv_id := by rw [← NatTrans.mapMixedComplex_comp, α.hom_inv_id]; simp
  inv_hom_id := by rw [← NatTrans.mapMixedComplex_comp, α.inv_hom_id]; simp

end CategoryTheory.NatIso

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An original mixed map is invertible when its original native chain map
is invertible. The inverse mixed square comes from the forward square. -/
theorem isIso_of_underlying {M N : MixedComplex C} (f : M ⟶ N) [IsIso f.underlying] : IsIso f := by
  let e : M ≅ N := isoOfUnderlying (asIso f.underlying) f.comm_B
  have h : e.hom = f := by apply MixedComplex.hom_ext; rfl
  rw [← h]
  infer_instance

end MixedComplex
