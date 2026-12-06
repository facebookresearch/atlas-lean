/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Parametrized additive cochains of a simplicial object

For a simplicial object `S` in a braided cartesian monoidal category and an internal commutative
additive group `B`, the cochains in degree `n` at parameter `T` are maps from the genuine
product `T ⊗ Sₙ` to `B`. Both simplex and parameter restrictions are precomposition. The
alternating coface complex gives the signed sum of restrictions along the simplicial faces as
coboundary. This applies in particular to the simplicial object of pairwise-related tuples.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.AddMonObj Simplicial

namespace AlgebraicTopology.SimplicialCochains

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (B : C) [AddGrpObj B] [IsCommAddMonObj B]

/-- Precomposition on maps into an internal commutative additive group, with the native
additive group structure on each hom type. -/
def precomp {P Q : C} (f : P ⟶ Q) :
    AddCommGrpCat.of (Q ⟶ B) ⟶ AddCommGrpCat.of (P ⟶ B) :=
  AddCommGrpCat.ofHom ((yonedaAddGrpObj B).map f.op).hom

/-- On elements, additive precomposition is ordinary composition of morphisms. -/
@[simp] theorem precomp_apply {P Q : C} (f : P ⟶ Q) (c : Q ⟶ B) :
    precomp B f c = f ≫ c := rfl

/-- Precomposition with the identity is the identity additive map. -/
@[simp] theorem precomp_id (P : C) : precomp B (𝟙 P) = 𝟙 (AddCommGrpCat.of (P ⟶ B)) :=
  AddCommGrpCat.ext (fun c ↦ Category.id_comp c)

/-- Precomposition reverses the order of a composite. -/
@[simp] theorem precomp_comp {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R) :
    precomp B (f ≫ g) = precomp B g ≫ precomp B f :=
  AddCommGrpCat.ext (fun c ↦ Category.assoc f g c)

variable (S : SimplicialObject C)

/-- The cosimplicial additive groups of cochains at each parameter object. In simplex degree
`K` at parameter `T` the group consists of maps `T ⊗ S(K) ⟶ B`. A simplex map restricts
along the simplex factor, and a morphism of parameters restricts along the parameter factor. -/
def cochainObjects : Cᵒᵖ ⥤ CosimplicialObject AddCommGrpCat.{v} where
  obj T :=
    { obj K := AddCommGrpCat.of ((T.unop ⊗ S.obj (op K)) ⟶ B)
      map f := precomp B (T.unop ◁ S.map f.op)
      map_id K := by rw [op_id, S.map_id, whiskerLeft_id, precomp_id]
      map_comp f g := by rw [op_comp, S.map_comp, whiskerLeft_comp, precomp_comp] }
  map {T U} f :=
    { app K := precomp B (f.unop ▷ S.obj (op K))
      naturality K L θ := by
        change precomp B (T.unop ◁ S.map θ.op) ≫ precomp B (f.unop ▷ S.obj (op L)) =
          precomp B (f.unop ▷ S.obj (op K)) ≫ precomp B (U.unop ◁ S.map θ.op)
        rw [← precomp_comp, ← precomp_comp]
        simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id] }
  map_id T := by
    apply NatTrans.ext
    funext K
    change precomp B ((𝟙 T).unop ▷ S.obj (op K)) = 𝟙 _
    rw [unop_id, id_whiskerRight, precomp_id]
  map_comp f g := by
    apply NatTrans.ext
    funext K
    change precomp B ((f ≫ g).unop ▷ S.obj (op K)) =
      precomp B (f.unop ▷ S.obj (op K)) ≫ precomp B (g.unop ▷ S.obj (op K))
    rw [unop_comp, comp_whiskerRight, precomp_comp]

variable (T : C)

/-- An order-preserving simplex map acts on cochains by restricting the simplex factor,
without changing the parameter. -/
@[simp] theorem simplex_map_apply {K L : SimplexCategory} (θ : K ⟶ L)
    (c : T ⊗ S.obj (op K) ⟶ B) :
    ((cochainObjects B S).obj (op T)).map θ c = (T ◁ S.map θ.op) ≫ c := rfl

/-- A coface acts on a cochain by precomposition with the corresponding face on the simplex
factor of the parameter product. -/
@[simp] theorem coface_apply {n : ℕ} (i : Fin (n + 2))
    (c : T ⊗ S _⦋n⦌ ⟶ B) :
    ((cochainObjects B S).obj (op T)).δ i c = (T ◁ S.δ i) ≫ c := rfl

/-- A codegeneracy acts by precomposition with the corresponding degeneracy on the simplex
factor of the parameter product. -/
@[simp] theorem codegeneracy_apply {n : ℕ} (i : Fin (n + 1))
    (c : T ⊗ S _⦋n + 1⦌ ⟶ B) :
    ((cochainObjects B S).obj (op T)).σ i c = (T ◁ S.σ i) ≫ c := rfl

/-- The alternating coface complex of the parametrized cosimplicial additive groups. -/
def raw : Cᵒᵖ ⥤ CochainComplex AddCommGrpCat.{v} ℕ :=
  cochainObjects B S ⋙ alternatingCofaceMapComplex _

/-- Restricting a raw cochain along a parameter map precomposes it on the parameter factor. -/
@[simp] theorem raw_map_apply {U : C} (a : U ⟶ T) (n : ℕ) (c : T ⊗ S _⦋n⦌ ⟶ B) :
    ((raw B S).map a.op).f n c = (a ▷ S _⦋n⦌) ≫ c := rfl

/-- The raw coboundary is the alternating sum of pullbacks along the simplicial faces. -/
theorem raw_d_apply (n : ℕ) (c : T ⊗ S _⦋n⦌ ⟶ B) :
    ((raw B S).obj (op T)).d n (n + 1) c =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ((T ◁ S.δ i) ≫ c) := by
  let X : CosimplicialObject AddCommGrpCat.{v} := (cochainObjects B S).obj (op T)
  have hd : (AlternatingCofaceMapComplex.obj X).d n (n + 1) =
      AlternatingCofaceMapComplex.objD X n :=
    CochainComplex.of_d (fun m ↦ X.obj ⦋m⦌) (AlternatingCofaceMapComplex.objD X) n
  change (AlternatingCofaceMapComplex.obj X).d n (n + 1) c = _
  rw [hd]
  let eval : (X.obj ⦋n⦌ ⟶ X.obj ⦋n + 1⦌) →+ X.obj ⦋n + 1⦌ :=
    (AddMonoidHom.eval c).comp (AddCommGrpCat.homAddEquiv.toAddMonoidHom)
  change eval (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • X.δ i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

/-- Two successive raw coboundaries compose to zero. -/
theorem raw_d_squared (n : ℕ) :
    ((raw B S).obj (op T)).d n (n + 1) ≫ ((raw B S).obj (op T)).d (n + 1) (n + 2) = 0 :=
  HomologicalComplex.d_comp_d _ _ _ _

/-- Parameter restriction commutes with the raw coboundary. -/
theorem raw_map_d {U : C} (a : U ⟶ T) (n : ℕ) :
    ((raw B S).map a.op).f n ≫ ((raw B S).obj (op U)).d n (n + 1) =
      ((raw B S).obj (op T)).d n (n + 1) ≫ ((raw B S).map a.op).f (n + 1) :=
  ((raw B S).map a.op).comm n (n + 1)

end AlgebraicTopology.SimplicialCochains
