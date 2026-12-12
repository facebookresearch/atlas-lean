/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.ComposableArrows.NerveFaces
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Category bar objects with coefficients

For M : C → A, the degree-n bar object is the coproduct of M(F.left) over
length-n composable-arrow chains F in C. Its face and degeneracy maps apply
the coefficient functor to the corresponding endpoint arrows. Coproduct
injections characterize these maps. The coefficient category requires sized
coproducts. Maps for all simplex arrows assemble these objects into a simplicial object;
its functor laws give the simplicial identities. In a preadditive coefficient category,
the native alternating-face construction gives the coefficient bar complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.nerve
open scoped Simplicial

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.CategoryHomology

variable {C : Type u₁} [Category.{v₁} C]
  {A : Type u₂} [Category.{v₂} A]
  [HasCoproducts.{max u₁ v₁} A]
  (M : CategoryTheory.Functor C A)

/-- The family of coefficient objects indexed by degree-`n` chains. -/
def coefficientBarFamily (n : ℕ) : ComposableArrows C n → A :=
  fun F ↦ M.obj F.left

/-- Degree-`n` coefficient bar object. -/
noncomputable abbrev coefficientBarObj (n : ℕ) : A :=
  ∐ coefficientBarFamily M n

/-- Inclusion of the summand indexed by a composable-arrow diagram. -/
noncomputable abbrev coefficientBarι {n : ℕ} (F : ComposableArrows C n) :
    M.obj F.left ⟶ coefficientBarObj M n :=
  Sigma.ι (coefficientBarFamily M n) F

/-- Morphisms out of a coefficient bar object are determined on its summands. -/
theorem coefficientBar_hom_ext {n : ℕ} {Z : A}
    (f g : coefficientBarObj M n ⟶ Z)
    (h : ∀ F, coefficientBarι M F ≫ f = coefficientBarι M F ≫ g) :
    f = g :=
  Sigma.hom_ext f g h

/-- Coefficient morphism on a face summand. -/
noncomputable def coefficientFaceHom {n : ℕ} (i : Fin (n + 2))
    (F : ComposableArrows C (n + 1)) :
    M.obj F.left ⟶ M.obj ((nerve C).δ i F).left :=
  M.map (faceLeftHom i F)

/-- Face map of coefficient bar objects. -/
noncomputable def coefficientBarFace {n : ℕ} (i : Fin (n + 2)) :
    coefficientBarObj M (n + 1) ⟶ coefficientBarObj M n :=
  Sigma.map' (f := coefficientBarFamily M n)
    (g := coefficientBarFamily M (n + 1))
    (fun F ↦ (nerve C).δ i F) (coefficientFaceHom M i)

/-- Formula for a coefficient bar face on a coproduct summand. -/
@[reassoc (attr := simp)]
theorem coefficientBarι_face {n : ℕ} (i : Fin (n + 2))
    (F : ComposableArrows C (n + 1)) :
    coefficientBarι M F ≫ coefficientBarFace M i =
      coefficientFaceHom M i F ≫
        coefficientBarι M ((nerve C).δ i F) := by
  dsimp [coefficientBarFace, coefficientBarι, Sigma.map']
  exact Sigma.ι_comp_desc _ F

omit [HasCoproducts.{max u₁ v₁} A] in
/-- The coefficient morphism of the zeroth face is the image of the first arrow. -/
@[simp]
theorem coefficientFaceHom_zero {n : ℕ} (F : ComposableArrows C (n + 1)) :
    coefficientFaceHom M (0 : Fin (n + 2)) F =
      M.map (F.map' 0 1) := rfl

/-- Formula for the zeroth face on a coproduct summand. -/
@[reassoc (attr := simp)]
theorem coefficientBarι_face_zero {n : ℕ}
    (F : ComposableArrows C (n + 1)) :
    coefficientBarι M F ≫ coefficientBarFace M (0 : Fin (n + 2)) =
      M.map (F.map' 0 1) ≫
        coefficientBarι M ((nerve C).δ 0 F) := by
  rw [coefficientBarι_face, coefficientFaceHom_zero]
  rfl

/-- Coefficient morphism on a degeneracy summand. -/
noncomputable def coefficientDegeneracyHom {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    M.obj F.left ⟶ M.obj ((nerve C).σ i F).left :=
  M.map (degeneracyLeftHom i F)

omit [HasCoproducts.{max u₁ v₁} A] in
/-- The coefficient morphism on a degeneracy summand is the coefficient functor applied to its
endpoint arrow. -/
@[simp]
theorem coefficientDegeneracyHom_eq {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    coefficientDegeneracyHom M i F =
      M.map (degeneracyLeftHom i F) := rfl

/-- Degeneracy map of coefficient bar objects. -/
noncomputable def coefficientBarDegeneracy {n : ℕ} (i : Fin (n + 1)) :
    coefficientBarObj M n ⟶ coefficientBarObj M (n + 1) :=
  Sigma.map' (f := coefficientBarFamily M (n + 1))
    (g := coefficientBarFamily M n)
    (fun F ↦ (nerve C).σ i F) (coefficientDegeneracyHom M i)

/-- Formula for a coefficient bar degeneracy on a coproduct summand. -/
@[reassoc (attr := simp)]
theorem coefficientBarι_degeneracy {n : ℕ} (i : Fin (n + 1))
    (F : ComposableArrows C n) :
    coefficientBarι M F ≫ coefficientBarDegeneracy M i =
      coefficientDegeneracyHom M i F ≫
        coefficientBarι M ((nerve C).σ i F) := by
  dsimp [coefficientBarDegeneracy, coefficientBarι, Sigma.map']
  exact Sigma.ι_comp_desc _ F

/-- A simplex arrow reindexes each chain and applies the coefficient functor
to its endpoint arrow. -/
def coefficientBarSimplexMap {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    coefficientBarObj M Δ.unop.len ⟶ coefficientBarObj M Δ'.unop.len :=
  Sigma.map' (f := coefficientBarFamily M Δ'.unop.len)
    (g := coefficientBarFamily M Δ.unop.len)
    (fun F => (nerve C).map f F) (fun F => M.map (nerve.mapLeftHom f F))

/-- A coefficient bar map is characterized on each chain summand. -/
@[reassoc (attr := simp)]
theorem coefficientBarι_simplexMap {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ')
    (F : (nerve C).obj Δ) :
    coefficientBarι M F ≫ coefficientBarSimplexMap M f =
      M.map (nerve.mapLeftHom f F) ≫ coefficientBarι M ((nerve C).map f F) := by
  dsimp only [coefficientBarSimplexMap, coefficientBarι, Sigma.map']
  exact Sigma.ι_comp_desc _ F

/-- The coefficient bar is a simplicial object, with the given chain-indexed coproduct terms. -/
def coefficientBarSimplicial : SimplicialObject A where
  obj Δ := coefficientBarObj M Δ.unop.len
  map f := coefficientBarSimplexMap M f
  map_id Δ := by
    apply coefficientBar_hom_ext M
    intro F
    calc
      coefficientBarι M F ≫ coefficientBarSimplexMap M (𝟙 Δ) =
          M.map (nerve.mapLeftHom (𝟙 Δ) F) ≫
            coefficientBarι M ((nerve C).map (𝟙 Δ) F) :=
        coefficientBarι_simplexMap (Δ := Δ) (Δ' := Δ) M (𝟙 Δ) F
      _ = M.map (𝟙 F.left) ≫ coefficientBarι M F :=
        congrArg (fun t : F.left ⟶ F.left => M.map t ≫ coefficientBarι M F)
          (nerve.mapLeftHom_id (C := C) Δ F)
      _ = coefficientBarι M F ≫ 𝟙 _ := by
        simp only [M.map_id, Category.id_comp, Category.comp_id]
  map_comp {Δ₁ Δ₂ Δ₃} f g := by
    apply coefficientBar_hom_ext M
    intro F
    symm
    calc
      coefficientBarι M F ≫ coefficientBarSimplexMap M f ≫ coefficientBarSimplexMap M g =
          M.map (nerve.mapLeftHom f F) ≫ coefficientBarι M ((nerve C).map f F) ≫
            coefficientBarSimplexMap M g :=
        coefficientBarι_simplexMap_assoc (Δ := Δ₁) (Δ' := Δ₂) M f F
          (coefficientBarSimplexMap M g)
      _ = M.map (nerve.mapLeftHom f F) ≫
          (M.map (nerve.mapLeftHom g ((nerve C).map f F)) ≫
            coefficientBarι M ((nerve C).map g ((nerve C).map f F))) :=
        congrArg (fun t : M.obj ((nerve C).map f F).left ⟶
            coefficientBarObj M Δ₃.unop.len => M.map (nerve.mapLeftHom f F) ≫ t)
          (coefficientBarι_simplexMap (Δ := Δ₂) (Δ' := Δ₃) M g ((nerve C).map f F))
      _ = (M.map (nerve.mapLeftHom f F) ≫
          M.map (nerve.mapLeftHom g ((nerve C).map f F))) ≫
            coefficientBarι M ((nerve C).map g ((nerve C).map f F)) :=
        (Category.assoc _ _ _).symm
      _ = M.map (nerve.mapLeftHom f F ≫ nerve.mapLeftHom g ((nerve C).map f F)) ≫
          coefficientBarι M ((nerve C).map g ((nerve C).map f F)) :=
        congrArg (fun t : M.obj F.left ⟶ M.obj ((nerve C).map g ((nerve C).map f F)).left =>
            t ≫ coefficientBarι M ((nerve C).map g ((nerve C).map f F)))
          (M.map_comp (nerve.mapLeftHom f F)
            (nerve.mapLeftHom g ((nerve C).map f F))).symm
      _ = M.map (nerve.mapLeftHom (f ≫ g) F) ≫
          coefficientBarι M ((nerve C).map g ((nerve C).map f F)) :=
        congrArg (fun t : F.left ⟶ ((nerve C).map g ((nerve C).map f F)).left =>
            M.map t ≫ coefficientBarι M ((nerve C).map g ((nerve C).map f F)))
          (nerve.mapLeftHom_comp (C := C) f g F)
      _ = coefficientBarι M F ≫ coefficientBarSimplexMap M (f ≫ g) :=
        (coefficientBarι_simplexMap (Δ := Δ₁) (Δ' := Δ₃) M (f ≫ g) F).symm

/-- The degree-n object of the coefficient bar is its original chain-indexed coproduct. -/
@[simp]
theorem coefficientBarSimplicial_obj (n : ℕ) :
    (coefficientBarSimplicial M).obj (Opposite.op ⦋n⦌) = coefficientBarObj M n := rfl

/-- The simplicial faces are the original coefficient face maps. -/
@[simp]
theorem coefficientBarSimplicial_δ {n : ℕ} (i : Fin (n + 2)) :
    (coefficientBarSimplicial M).δ i = coefficientBarFace M i := rfl

/-- The simplicial degeneracies are the original coefficient degeneracy maps. -/
@[simp]
theorem coefficientBarSimplicial_σ {n : ℕ} (i : Fin (n + 1)) :
    (coefficientBarSimplicial M).σ i = coefficientBarDegeneracy M i := rfl

section Complex

variable [Preadditive A]

/-- The coefficient bar complex is the native alternating-face complex of the simplicial bar. -/
def coefficientBarComplex : ChainComplex A ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex A).obj (coefficientBarSimplicial M)

/-- The coefficient bar complex retains the original coefficient objects in each degree. -/
@[simp]
theorem coefficientBarComplex_X (n : ℕ) :
    (coefficientBarComplex M).X n = coefficientBarObj M n := rfl

/-- The coefficient bar differential is the signed sum of its original face maps. -/
theorem coefficientBarComplex_d (n : ℕ) :
    (coefficientBarComplex M).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • coefficientBarFace M i := by
  simp only [coefficientBarComplex, AlgebraicTopology.alternatingFaceMapComplex_obj_d,
    AlgebraicTopology.AlternatingFaceMapComplex.objD, coefficientBarSimplicial_δ]
  rfl

end Complex

end CategoryTheory.CategoryHomology

end
