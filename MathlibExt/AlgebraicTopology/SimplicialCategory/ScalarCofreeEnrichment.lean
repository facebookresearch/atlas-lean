/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.ScalarCategoryFunctoriality

/-!
# Cofree enrichment at a simplex degree

For a degree `q` and an ordinary category `E`, the cofree simplicial enrichment has degree-`n` Hom
simplices given by families of arrows of `E` indexed by maps `n ⟶ q` in the opposite simplex
category. Its operators act by precomposition, and identities and composition act componentwise.
Evaluation at the identity operator in degree `q` gives an ordinary functor to `E`.
-/

noncomputable section
universe u v
open CategoryTheory MonoidalCategory

namespace SSet.ScalarCofree

variable (q : SimplexCategoryᵒᵖ) (E : Type v) [Category.{u} E]

/-- For an ordinary category `E`, degree `q` and objects `x,y`, the simplicial Hom object whose
degree-`n` simplices are families `(n ⟶ q) → (x ⟶ y)` and whose operators act by
precomposition. -/
def homObject (x y : E) : SSet.{u} where
  obj n := (n ⟶ q) → (x ⟶ y)
  map f := ↾fun h θ => h (f ≫ θ)
  map_id _n := by
    apply ConcreteCategory.hom_ext
    intro h
    funext θ
    exact congrArg h (Category.id_comp θ)
  map_comp _f _g := by
    apply ConcreteCategory.hom_ext
    intro h
    funext θ
    exact congrArg h (Category.assoc _ _ _)

/-- For objects `x,y` of `E`, a simplex operator `f : n ⟶ m`, an operator-indexed Hom family `h`
and `θ : m ⟶ q`, the cofree Hom operator satisfies `(homObject q E x y).map f h θ = h (f ≫
θ)`. -/
theorem homObject_map (x y : E) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (h : (homObject q E x y).obj n) (θ : m ⟶ q) :
    (homObject q E x y).map f h θ = h (f ≫ θ) := rfl

/-- For an object `x` of `E`, the cofree enriched identity given in every degree by the constant
family with value `𝟙 x`. -/
def identity (x : E) : 𝟙_ SSet.{u} ⟶ homObject q E x x where
  app _n := ↾fun _ _θ => 𝟙 x
  naturality _n _m _f := by
    apply ConcreteCategory.hom_ext
    intro h
    rfl

/-- For objects `x,y,z` of `E`, the cofree enriched composition map that composes the two arrow
families at each operator. -/
def composition (x y z : E) : homObject q E x y ⊗ homObject q E y z ⟶ homObject q E x z where
  app _n := ↾fun h θ => h.1 θ ≫ h.2 θ
  naturality _n _m _f := by
    apply ConcreteCategory.hom_ext
    intro h
    rfl

/-- For objects `x,y` of `E`, cofree composition with the identity family at `x`, after the
inverse left unitor, is the identity on `homObject q E x y`. -/
theorem identity_comp (x y : E) :
    (λ_ (homObject q E x y)).inv ≫ identity q E x ▷ _ ≫ composition q E x x y = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro h
  funext θ
  exact Category.id_comp (h θ)

/-- For objects `x,y` of `E`, cofree composition with the identity family at `y`, after the
inverse right unitor, is the identity on `homObject q E x y`. -/
theorem comp_identity (x y : E) :
    (ρ_ (homObject q E x y)).inv ≫ _ ◁ identity q E y ≫ composition q E x y y = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro h
  funext θ
  exact Category.comp_id (h θ)

/-- For objects `a,b,c,d` of `E`, the two iterated cofree composition maps agree after the
associator, by componentwise associativity in `E`. -/
theorem composition_assoc (a b c d : E) :
    (α_ _ _ _).inv ≫ composition q E a b c ▷ _ ≫ composition q E a c d =
      _ ◁ composition q E b c d ≫ composition q E a b d := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro h
  funext θ
  exact Category.assoc (h.1 θ) (h.2.1 θ) (h.2.2 θ)

/-- For an ordinary category `E` and degree `q`, the simplicial enrichment on its objects with
operator-indexed Hom families and componentwise identities and composition. -/
@[instance_reducible]
def enrichment : EnrichedCategory SSet.{u} E where
  Hom := homObject q E
  id := identity q E
  comp := composition q E
  id_comp := identity_comp q E
  comp_id := comp_identity q E
  assoc := composition_assoc q E

/-- For an ordinary category `E` and degree `q`, the functor from the degree-`q` category of its
cofree enrichment to `E` that evaluates each arrow family at `𝟙 q`. -/
def evaluation :
    let _ : EnrichedCategory SSet.{u} E := enrichment q E
    ScalarObject E q ⥤ E := by
  let _ : EnrichedCategory SSet.{u} E := enrichment q E
  exact {
    obj x := x.obj
    map h := h (𝟙 q)
    map_id _x := rfl
    map_comp _f _g := rfl }

end SSet.ScalarCofree
