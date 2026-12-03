/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryHomology.BarSimplicial

/-!
# Functoriality of coefficient category bars

A natural transformation of coefficient functors gives maps of bar objects,
simplicial bars, normalized bar complexes and category homology with
coefficients. Their identity and composition laws follow from the coproduct
coordinates. The normalized-complex and homology constructions retain their
abelian coefficient-category hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.nerve

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.CategoryHomology

variable {C : Type u₁} [Category.{v₁} C]
  {A : Type u₂} [Category.{v₂} A]
  [HasCoproducts.{max u₁ v₁} A]
  {M N P : CategoryTheory.Functor C A}

/-- Degreewise map of coefficient bar objects induced by a natural transformation of coefficients.
-/
noncomputable def coefficientBarMap (α : M ⟶ N) (n : ℕ) :
    coefficientBarObj M n ⟶ coefficientBarObj N n :=
  Limits.Sigma.map (f := coefficientBarFamily N n)
    (g := coefficientBarFamily M n) (fun F ↦ α.app F.left)

/-- Formula for a coefficient bar map on a coproduct summand. -/
@[reassoc (attr := simp)]
theorem coefficientBarι_map (α : M ⟶ N) {n : ℕ}
    (F : ComposableArrows C n) :
    coefficientBarι M F ≫ coefficientBarMap α n =
      α.app F.left ≫ coefficientBarι N F := by
  let η : Discrete.functor (coefficientBarFamily M n) ⟶
      Discrete.functor (coefficientBarFamily N n) :=
    Discrete.natTrans fun X ↦ α.app X.as.left
  change colimit.ι (Discrete.functor (coefficientBarFamily M n))
      (Discrete.mk F) ≫ colimMap η =
    α.app F.left ≫
      colimit.ι (Discrete.functor (coefficientBarFamily N n)) (Discrete.mk F)
  exact ι_colimMap η (Discrete.mk F)

/-- The degreewise coefficient bar map preserves identity natural transformations. -/
@[simp]
theorem coefficientBarMap_id (n : ℕ) :
    coefficientBarMap (𝟙 M) n = 𝟙 _ := by
  apply coefficientBar_hom_ext M
  intro F
  rw [coefficientBarι_map]
  change 𝟙 _ ≫ coefficientBarι M F = coefficientBarι M F ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The degreewise coefficient bar map preserves composition of coefficient natural
transformations. -/
@[simp]
theorem coefficientBarMap_comp (α : M ⟶ N) (β : N ⟶ P) (n : ℕ) :
    coefficientBarMap (α ≫ β) n =
      coefficientBarMap α n ≫ coefficientBarMap β n := by
  apply coefficientBar_hom_ext M
  intro F
  calc
    coefficientBarι M F ≫ coefficientBarMap (α ≫ β) n =
        (α ≫ β).app F.left ≫ coefficientBarι P F :=
      coefficientBarι_map (α ≫ β) F
    _ = (α.app F.left ≫ β.app F.left) ≫ coefficientBarι P F := rfl
    _ = α.app F.left ≫ (β.app F.left ≫ coefficientBarι P F) :=
      Category.assoc _ _ _
    _ = α.app F.left ≫
        (coefficientBarι N F ≫ coefficientBarMap β n) := by
      rw [coefficientBarι_map]
    _ = (α.app F.left ≫ coefficientBarι N F) ≫
        coefficientBarMap β n := (Category.assoc _ _ _).symm
    _ = (coefficientBarι M F ≫ coefficientBarMap α n) ≫
        coefficientBarMap β n := by rw [coefficientBarι_map]
    _ = coefficientBarι M F ≫
        (coefficientBarMap α n ≫ coefficientBarMap β n) :=
      Category.assoc _ _ _

/-- Let `M,N : C → A` be covariant coefficient functors, with `A` admitting the
chain-indexed coproducts. A natural transformation `α : M → N` commutes with the bar map
of every simplex arrow `f : Δ → Δ'`: coefficient transport in degree `Δ.len` followed by
reindexing equals reindexing followed by coefficient transport in degree `Δ'.len`. -/
theorem coefficientBarMap_naturality_simplex (α : M ⟶ N)
    {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    coefficientBarMap α Δ.unop.len ≫ coefficientBarSimplexMap N f =
      coefficientBarSimplexMap M f ≫ coefficientBarMap α Δ'.unop.len := by
  apply coefficientBar_hom_ext M
  intro F
  have hN : coefficientBarι N F ≫ coefficientBarSimplexMap N f =
      N.map (nerve.mapLeftHom f F) ≫ coefficientBarι N ((nerve C).map f F) :=
    coefficientBarι_simplexMap (Δ := Δ) (Δ' := Δ') N f F
  have hα : coefficientBarι M ((nerve C).map f F) ≫
      coefficientBarMap α Δ'.unop.len =
        α.app ((nerve C).map f F).left ≫ coefficientBarι N ((nerve C).map f F) :=
    coefficientBarι_map α ((nerve C).map f F)
  have hNat : α.app F.left ≫ N.map (nerve.mapLeftHom f F) =
      M.map (nerve.mapLeftHom f F) ≫ α.app ((nerve C).map f F).left :=
    (α.naturality (nerve.mapLeftHom f F)).symm
  calc
    coefficientBarι M F ≫ coefficientBarMap α Δ.unop.len ≫
        coefficientBarSimplexMap N f =
          α.app F.left ≫ coefficientBarι N F ≫ coefficientBarSimplexMap N f :=
      coefficientBarι_map_assoc α F (coefficientBarSimplexMap N f)
    _ = α.app F.left ≫
        (N.map (nerve.mapLeftHom f F) ≫ coefficientBarι N ((nerve C).map f F)) :=
      congrArg (fun k : N.obj F.left ⟶ coefficientBarObj N Δ'.unop.len =>
        α.app F.left ≫ k) hN
    _ = (α.app F.left ≫ N.map (nerve.mapLeftHom f F)) ≫
        coefficientBarι N ((nerve C).map f F) := (Category.assoc _ _ _).symm
    _ = (M.map (nerve.mapLeftHom f F) ≫ α.app ((nerve C).map f F).left) ≫
        coefficientBarι N ((nerve C).map f F) :=
      congrArg (fun k : M.obj F.left ⟶ N.obj ((nerve C).map f F).left =>
        k ≫ coefficientBarι N ((nerve C).map f F)) hNat
    _ = M.map (nerve.mapLeftHom f F) ≫
        (α.app ((nerve C).map f F).left ≫ coefficientBarι N ((nerve C).map f F)) :=
      Category.assoc _ _ _
    _ = M.map (nerve.mapLeftHom f F) ≫
        (coefficientBarι M ((nerve C).map f F) ≫ coefficientBarMap α Δ'.unop.len) :=
      congrArg (fun k : M.obj ((nerve C).map f F).left ⟶
          coefficientBarObj N Δ'.unop.len => M.map (nerve.mapLeftHom f F) ≫ k) hα.symm
    _ = coefficientBarι M F ≫ coefficientBarSimplexMap M f ≫
        coefficientBarMap α Δ'.unop.len :=
      (coefficientBarι_simplexMap_assoc (Δ := Δ) (Δ' := Δ') M f F
        (coefficientBarMap α Δ'.unop.len)).symm

/-- Coefficient bar maps commute with faces. -/
theorem coefficientBarMap_naturality_face (α : M ⟶ N)
    {n : ℕ} (i : Fin (n + 2)) :
    coefficientBarMap α (n + 1) ≫ coefficientBarFace N i =
      coefficientBarFace M i ≫ coefficientBarMap α n := by
  exact coefficientBarMap_naturality_simplex α (SimplexCategory.δ i).op

/-- Coefficient bar maps commute with degeneracies. -/
theorem coefficientBarMap_naturality_degeneracy (α : M ⟶ N)
    {n : ℕ} (i : Fin (n + 1)) :
    coefficientBarMap α n ≫ coefficientBarDegeneracy N i =
      coefficientBarDegeneracy M i ≫ coefficientBarMap α (n + 1) := by
  exact coefficientBarMap_naturality_simplex α (SimplexCategory.σ i).op

/-- Morphism of simplicial coefficient-bar data. -/
noncomputable def coefficientBarDataMap (α : M ⟶ N) :
    coefficientBarData M ⟶ coefficientBarData N where
  app := coefficientBarMap α
  w_δ := coefficientBarMap_naturality_face α
  w_σ := coefficientBarMap_naturality_degeneracy α

/-- The morphism of coefficient simplicial data induced by an identity is the identity. -/
@[simp]
theorem coefficientBarDataMap_id :
    coefficientBarDataMap (𝟙 M) = 𝟙 _ := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  exact coefficientBarMap_id n

/-- Composition of coefficient natural transformations induces composition of their simplicial
data morphisms. -/
@[simp]
theorem coefficientBarDataMap_comp (α : M ⟶ N) (β : N ⟶ P) :
    coefficientBarDataMap (α ≫ β) =
      coefficientBarDataMap α ≫ coefficientBarDataMap β := by
  apply SimplicialObject.Data.Hom.ext
  intro n
  exact coefficientBarMap_comp α β n

/-- Coefficient bar as a functor to simplicial data. -/
noncomputable def coefficientBarDataFunctor :
    (C ⥤ A) ⥤ SimplicialObject.Data A where
  obj := coefficientBarData
  map := coefficientBarDataMap

/-- Simplicial coefficient-bar map induced by a natural transformation. -/
noncomputable def coefficientBarSimplicialMap (α : M ⟶ N) :
    coefficientBarSimplicial M ⟶ coefficientBarSimplicial N where
  app Δ := coefficientBarMap α Δ.unop.len
  naturality := by
    intro Δ Δ' f
    exact (coefficientBarMap_naturality_simplex α f).symm

/-- Coefficient bar as a functor to the canonical simplicial objects. -/
noncomputable def coefficientBarSimplicialFunctor :
    (C ⥤ A) ⥤ SimplicialObject A where
  obj := coefficientBarSimplicial
  map := coefficientBarSimplicialMap
  map_id M := by
    apply NatTrans.ext
    funext Δ
    change coefficientBarMap (𝟙 M) Δ.unop.len =
      𝟙 (coefficientBarObj M Δ.unop.len)
    exact coefficientBarMap_id (M := M) Δ.unop.len
  map_comp {M N P} α β := by
    apply NatTrans.ext
    funext Δ
    change coefficientBarMap (α ≫ β) Δ.unop.len =
      coefficientBarMap α Δ.unop.len ≫ coefficientBarMap β Δ.unop.len
    exact coefficientBarMap_comp α β Δ.unop.len

/-- The coefficient simplicial bar functor evaluates to the simplicial bar of its given
coefficient diagram. -/
@[simp]
theorem coefficientBarSimplicialFunctor_obj (M : C ⥤ A) :
    (coefficientBarSimplicialFunctor (C := C) (A := A)).obj M =
      coefficientBarSimplicial M := rfl

/-- The coefficient simplicial bar functor sends a natural transformation to the induced
simplicial bar map. -/
@[simp]
theorem coefficientBarSimplicialFunctor_map (α : M ⟶ N) :
    (coefficientBarSimplicialFunctor (C := C) (A := A)).map α =
      coefficientBarSimplicialMap α := rfl

section

variable [Abelian A]

/-- Normalized coefficient-bar complex as a functor of coefficients. -/
noncomputable def normalizedCoefficientBarComplexFunctor :
    (C ⥤ A) ⥤ ChainComplex A ℕ :=
  coefficientBarSimplicialFunctor ⋙ AlgebraicTopology.normalizedMooreComplex A

/-- The normalized coefficient bar functor evaluates to the normalized bar complex of its
coefficient diagram. -/
@[simp]
theorem normalizedCoefficientBarComplexFunctor_obj (M : C ⥤ A) :
    (normalizedCoefficientBarComplexFunctor (C := C) (A := A)).obj M =
      normalizedCoefficientBarComplex M := rfl

/-- Category homology with coefficients as a functor of the coefficient system. -/
noncomputable def homologyWithCoefficientsFunctor (n : ℕ) :
    (C ⥤ A) ⥤ A :=
  normalizedCoefficientBarComplexFunctor ⋙
    HomologicalComplex.homologyFunctor A (ComplexShape.down ℕ) n

/-- The degree-n coefficient homology functor evaluates to category homology with the given
coefficient diagram. -/
@[simp]
theorem homologyWithCoefficientsFunctor_obj (M : C ⥤ A) (n : ℕ) :
    (homologyWithCoefficientsFunctor (C := C) (A := A) n).obj M =
      homologyWithCoefficients M n := rfl

end
end CategoryTheory.CategoryHomology

end
