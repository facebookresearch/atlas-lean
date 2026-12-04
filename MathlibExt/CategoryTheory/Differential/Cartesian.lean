/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Differential.LeftAdditive

/-!
# Cartesian differential categories

A cartesian differential operator sends `f : X ⟶ Y` to `differential f : X ⊗ X ⟶ Y`.
The first factor is the direction, the second the base point. The class below states all
seven Blute–Cockett–Seely axioms as equalities of morphisms, with arbitrary parameter objects
in CD2, CD6 and CD7. No well-pointedness, additive inverses or concrete model is required.

The operator gives an endofunctor with `T X = X ⊗ X` and
`T f = ⟨differential f, snd ≫ f⟩`, together with a natural projection and zero section.

## References

* R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*,
  Theory and Applications of Categories 22 (2009), no. 23, 622–672,
  Definition 2.1.1, Remark 2.1.3 and Definition 2.1.4.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, Definition 4.1.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory

/-- A cartesian differential category is a cartesian left-additive category with an operator
`differential f : X ⊗ X ⟶ Y`, in direction-first order, satisfying CD1–CD7: additivity in
`f`, additivity in the direction, derivatives of identities and projections, pairing,
the chain rule, linearity in the direction and symmetry of second derivatives. -/
class CartesianDifferentialCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [LeftAdditive C] [CartesianLeftAdditive C] where
  /-- The differential, with the direction first and the base point second. -/
  differential : ∀ {X Y : C}, (X ⟶ Y) → (X ⊗ X ⟶ Y)
  /-- CD1: differentiation preserves sums of morphisms. -/
  differential_add : ∀ {X Y : C} (f g : X ⟶ Y),
    differential (f + g) = differential f + differential g
  /-- CD1: differentiation preserves zero morphisms. -/
  differential_zero : ∀ X Y : C, differential (0 : X ⟶ Y) = 0
  /-- CD2: the differential is additive in the direction, under arbitrary parameters. -/
  direction_add : ∀ {T X Y : C} (f : X ⟶ Y) (a b x : T ⟶ X),
    lift (a + b) x ≫ differential f =
      lift a x ≫ differential f + lift b x ≫ differential f
  /-- CD2: the differential vanishes in the zero direction. -/
  direction_zero : ∀ {T X Y : C} (f : X ⟶ Y) (x : T ⟶ X),
    lift (0 : T ⟶ X) x ≫ differential f = 0
  /-- CD3: the derivative of the identity is the first projection. -/
  differential_id : ∀ X : C, differential (𝟙 X) = fst X X
  /-- CD3: the derivative of the first projection projects the first direction. -/
  differential_fst : ∀ X Y : C,
    differential (fst X Y) = fst (X ⊗ Y) (X ⊗ Y) ≫ fst X Y
  /-- CD3: the derivative of the second projection projects the second direction. -/
  differential_snd : ∀ X Y : C,
    differential (snd X Y) = fst (X ⊗ Y) (X ⊗ Y) ≫ snd X Y
  /-- CD4: differentiation commutes with pairing. -/
  differential_lift : ∀ {T X Y : C} (f : T ⟶ X) (g : T ⟶ Y),
    differential (lift f g) = lift (differential f) (differential g)
  /-- CD5: the chain rule, in the composition order `f ≫ g`. -/
  differential_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    differential (f ≫ g) = lift (differential f) (snd X X ≫ f) ≫ differential g
  /-- CD6: differentiating in the direction alone recovers the first differential. -/
  direction_linear : ∀ {T X Y : C} (f : X ⟶ Y) (a b x : T ⟶ X),
    lift (lift a (0 : T ⟶ X)) (lift b x) ≫ differential (differential f) =
      lift a x ≫ differential f
  /-- CD7: second derivatives in the base-point directions are symmetric. -/
  direction_symm : ∀ {T X Y : C} (f : X ⟶ Y) (a b x : T ⟶ X),
    lift (lift (0 : T ⟶ X) a) (lift b x) ≫ differential (differential f) =
      lift (lift (0 : T ⟶ X) b) (lift a x) ≫ differential (differential f)

namespace CartesianDifferentialCategory

attribute [simp] differential_add differential_zero differential_id differential_fst
  differential_snd differential_lift

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [LeftAdditive C]
  [CartesianLeftAdditive C] [CartesianDifferentialCategory C]

/-- Differentiation is an additive-monoid homomorphism `Hom(X,Y) →+ Hom(X ⊗ X,Y)`. -/
def differentialHom (X Y : C) : (X ⟶ Y) →+ (X ⊗ X ⟶ Y) where
  toFun := differential
  map_zero' := differential_zero X Y
  map_add' := differential_add

/-- Differentiation commutes with natural-number multiples without requiring negatives. -/
lemma differential_nsmul {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    differential (n • f) = n • differential f :=
  (differentialHom X Y).map_nsmul n f

/-- At any parameterized base point, the differential defines an additive-monoid
homomorphism of parameterized directions. -/
def atPoint {T X Y : C} (f : X ⟶ Y) (x : T ⟶ X) : (T ⟶ X) →+ (T ⟶ Y) where
  toFun a := lift a x ≫ differential f
  map_zero' := direction_zero f x
  map_add' a b := direction_add f a b x

/-- The parameterized chain rule applies `Df` to the direction and then `Dg` at `f(x)`. -/
lemma chain_rule {T X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (a x : T ⟶ X) :
    lift a x ≫ differential (f ≫ g) =
      lift (lift a x ≫ differential f) (x ≫ f) ≫ differential g := by
  rw [differential_comp, ← Category.assoc, comp_lift]
  simp

/-- The differential of the product `f ⊗ₘ g` consists of the differential of each component
on that component's direction and base point. -/
lemma differential_tensor {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    differential (f ⊗ₘ g) =
      lift (lift (fst (X ⊗ Y) (X ⊗ Y) ≫ fst X Y)
          (snd (X ⊗ Y) (X ⊗ Y) ≫ fst X Y) ≫ differential f)
        (lift (fst (X ⊗ Y) (X ⊗ Y) ≫ snd X Y)
          (snd (X ⊗ Y) (X ⊗ Y) ≫ snd X Y) ≫ differential g) := by
  rw [← lift_fst_comp_snd_comp, differential_lift, differential_comp, differential_comp]
  simp

/-- The second differential splits into the derivative in the direction and the derivative
in the base point: `D²f((a,b),(c,x)) = Df(a,x) + D²f((0,b),(c,x))`. -/
lemma second_differential_split {T X Y : C} (f : X ⟶ Y) (a b c x : T ⟶ X) :
    lift (lift a b) (lift c x) ≫ differential (differential f) =
      lift a x ≫ differential f +
        lift (lift (0 : T ⟶ X) b) (lift c x) ≫ differential (differential f) := by
  have h : lift a b = lift a (0 : T ⟶ X) + lift (0 : T ⟶ X) b := by
    rw [CartesianLeftAdditive.lift_add]
    simp
  rw [h, direction_add, direction_linear]

variable (C) in
/-- The tangent endofunctor in direction-first coordinates has `T X = X ⊗ X` and
`T f = ⟨Df, snd ≫ f⟩`, with `T(1_X) = 1_{X ⊗ X}` and `T(f ≫ g) = T f ≫ T g`. -/
@[implicit_reducible]
def tangentFunctor : C ⥤ C where
  obj X := X ⊗ X
  map f := lift (differential f) (snd _ _ ≫ f)
  map_id X := by simp
  map_comp f g := by
    apply hom_ext
    · simp [differential_comp]
    · simp

/-- The first component of `T f` is the direction-first differential `Df`. -/
@[reassoc (attr := simp)]
lemma tangentFunctor_map_fst {X Y : C} (f : X ⟶ Y) :
    (tangentFunctor C).map f ≫ fst Y Y = differential f := lift_fst _ _

/-- The second component of `T f` is `f` applied to the base point. -/
@[reassoc (attr := simp)]
lemma tangentFunctor_map_snd {X Y : C} (f : X ⟶ Y) :
    (tangentFunctor C).map f ≫ snd Y Y = snd X X ≫ f := lift_snd _ _

variable (C) in
/-- The natural projection `T ⟶ 1` sends a tangent pair `(v,x)` to its base point `x`. -/
def tangentProjection : tangentFunctor C ⟶ 𝟭 C where
  app X := snd X X
  naturality _ _ f := tangentFunctor_map_snd f

variable (C) in
/-- The natural zero section `1 ⟶ T` sends `x` to `(0,x)`, and satisfies
`f ≫ z_Y = z_X ≫ T f` for every morphism `f : X ⟶ Y`. -/
def tangentZero : 𝟭 C ⟶ tangentFunctor C where
  app X := lift (0 : X ⟶ X) (𝟙 X)
  naturality _ _ f := by
    apply hom_ext
    · simp [tangentFunctor, direction_zero]
    · simp [tangentFunctor]

/-- The zero section followed by the tangent projection is the identity natural transformation. -/
lemma tangentZero_projection : tangentZero C ≫ tangentProjection C = 𝟙 (𝟭 C) := by
  ext X
  exact lift_snd _ _

omit [CartesianDifferentialCategory C] in
/-- If every morphism is additive, `Df = fst ≫ f` satisfies CD1–CD7 and makes every map
linear for this differential structure. -/
@[instance_reducible]
def ofAllAdditive (h : ∀ {X Y : C} (f : X ⟶ Y), IsAdditive f) :
    CartesianDifferentialCategory C where
  differential f := fst _ _ ≫ f
  differential_add f g := LeftAdditive.comp_add _ f g
  differential_zero _ _ := LeftAdditive.comp_zero _
  direction_add f a b x := by simpa using (h f).add_comp a b
  direction_zero f x := by simpa using (h f).zero_comp
  differential_id _ := Category.comp_id _
  differential_fst _ _ := rfl
  differential_snd _ _ := rfl
  differential_lift f g := comp_lift _ f g
  differential_comp f g := by simp
  direction_linear f a b x := by simp
  direction_symm f a b x := by simp

end CartesianDifferentialCategory

end CategoryTheory
