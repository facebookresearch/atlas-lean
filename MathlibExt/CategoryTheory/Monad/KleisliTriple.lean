/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Kleisli triples and Kleisli categories

On a category `C : Type u` with morphisms in universe `v`, a Kleisli triple gives an object map,
a unit at every object, and an extension operation with three laws. Monicity of the unit components
is a separate condition. We use `CategoryTheory.Kleisli` on the induced `CategoryTheory.Monad`:
its objects come from `C`, a morphism from `X` to `Y` is represented by `X ⟶ T.obj Y`, its
identity is represented by `T.unit X`, and it composes `f` followed by `g` as `f ≫ T.extend g`.

## References

* Eugenio Moggi, *Notions of computation and monads*, Information and Computation 93(1),
  55–92 (1991), Section 1, Definitions 1.2–1.3, Examples 1.1 and 1.4 (partiality), and the
  forward construction in Proposition 1.6. <https://doi.org/10.1016/0890-5401(91)90052-4>
* Moggi credits E. Manes, *Algebraic Theories*, Graduate Texts in Mathematics 26, Springer,
  1976, for the presentation by Kleisli triples (Definition 1.2 and Proposition 1.6 in Moggi).
-/

@[expose] public section

namespace CategoryTheory

universe v u

/-- **Kleisli triple.** On a category `C : Type u` with morphisms in universe `v`, this consists
of an object map `T`, a unit `η_X : X ⟶ T X` for each object, and an extension
`f* : T X ⟶ T Y` for every `f : X ⟶ T Y`. The laws are `(η_X)* = 𝟙 (T X)`,
`η_X ≫ f* = f`, and `f* ≫ g* = (f ≫ g*)*` for `g : Y ⟶ T Z`, with `≫` denoting
composition in diagrammatic order. The units need not be monic.

For a triple `T`, the category is constructed separately as `Kleisli T.toMonad`.
The lemmas `KleisliTriple.kleisli_id_of` and `KleisliTriple.kleisli_comp_of` identify its
identities and composition. See Moggi, *Notions of computation and monads*, Section 1,
Definitions 1.2–1.3. -/
structure KleisliTriple (C : Type u) [Category.{v} C] where
  /-- The object of computations returning values in a given object. -/
  obj : C → C
  /-- The morphism sending each value to a computation. -/
  unit (X : C) : X ⟶ obj X
  /-- The extension of a morphism on values to one on computations. -/
  extend {X Y : C} (f : X ⟶ obj Y) : obj X ⟶ obj Y
  /-- Extending the unit gives the identity on computations. -/
  extend_unit (X : C) : extend (unit X) = 𝟙 (obj X)
  /-- Precomposing an extension with the unit recovers the original morphism. -/
  unit_extend {X Y : C} (f : X ⟶ obj Y) : unit X ≫ extend f = f
  /-- Composing two extensions agrees with extending their Kleisli composite. -/
  extend_comp {X Y Z : C} (f : X ⟶ obj Y) (g : Y ⟶ obj Z) :
    extend f ≫ extend g = extend (f ≫ extend g)

attribute [simp] KleisliTriple.extend_unit
attribute [reassoc (attr := simp)] KleisliTriple.unit_extend
attribute [reassoc (attr := simp)] KleisliTriple.extend_comp

namespace KleisliTriple

variable {C : Type u} [Category.{v} C] (T : KleisliTriple C)

/-- **Mono requirement.** Every unit of the Kleisli triple is a monomorphism in the base
category, as in Moggi, *Notions of computation and monads*, Definition 1.2. -/
def HasMonoUnit : Prop := ∀ X, Mono (T.unit X)

/-- **Mono requirement, componentwise.** A Kleisli triple has monic units if and only if each
unit is a monomorphism in the base category. -/
lemma hasMonoUnit_iff : T.HasMonoUnit ↔ ∀ X, Mono (T.unit X) := Iff.rfl

private lemma extend_comp_of_unit {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ T.obj Z) :
    T.extend (f ≫ T.unit Y) ≫ T.extend g = T.extend (f ≫ g) := by
  rw [T.extend_comp, Category.assoc, T.unit_extend]

/-- **Monad induced by a Kleisli triple.** The monad has object map `T.obj`, arrow map
`f ↦ T.extend (f ≫ T.unit Y)` for `f : X ⟶ Y`, unit `T.unit`, and multiplication at `X`
given by `T.extend (𝟙 (T.obj X))`. This is the forward construction in Moggi,
*Notions of computation and monads*, Proposition 1.6. -/
@[implicit_reducible, simps!]
def toMonad : CategoryTheory.Monad C where
  toFunctor :=
    { obj := T.obj
      map := fun {_ Y} f => T.extend (f ≫ T.unit Y)
      map_id := fun X => by rw [Category.id_comp, T.extend_unit]
      map_comp := fun _ _ => by rw [T.extend_comp_of_unit, Category.assoc] }
  η :=
    { app := T.unit
      naturality := fun X Y f => by
        change f ≫ T.unit Y = T.unit X ≫ T.extend (f ≫ T.unit Y)
        rw [T.unit_extend] }
  μ :=
    { app := fun X => T.extend (𝟙 (T.obj X))
      naturality := fun X Y f => by
        change T.extend (T.extend (f ≫ T.unit Y) ≫ T.unit (T.obj Y)) ≫
          T.extend (𝟙 (T.obj Y)) = T.extend (𝟙 (T.obj X)) ≫ T.extend (f ≫ T.unit Y)
        rw [T.extend_comp_of_unit, T.extend_comp, Category.comp_id, Category.id_comp] }
  assoc X := by
    change T.extend (T.extend (𝟙 (T.obj X)) ≫ T.unit (T.obj X)) ≫ T.extend (𝟙 (T.obj X)) =
      T.extend (𝟙 (T.obj (T.obj X))) ≫ T.extend (𝟙 (T.obj X))
    rw [T.extend_comp_of_unit, T.extend_comp, Category.comp_id, Category.id_comp]
  left_unit X := T.unit_extend (𝟙 (T.obj X))
  right_unit X := by
    change T.extend (T.unit X ≫ T.unit (T.obj X)) ≫ T.extend (𝟙 (T.obj X)) = 𝟙 (T.obj X)
    rw [T.extend_comp_of_unit, Category.comp_id, T.extend_unit]

/-- **Kleisli identity.** The base arrow underlying the identity on `X` in `Kleisli T.toMonad`
is the triple's unit at `X.of`. -/
lemma kleisli_id_of (X : Kleisli T.toMonad) : Kleisli.Hom.of (𝟙 X) = T.unit X.of := rfl

/-- **Composition in the Kleisli category of a triple.** The underlying arrow in `C` of a
composite `f ≫ g` in `Kleisli T.toMonad` is the underlying arrow of `f` followed by the
extension of the underlying arrow of `g`, as in Moggi, *Notions of computation and monads*,
Definition 1.3. -/
lemma kleisli_comp_of {X Y Z : Kleisli T.toMonad} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of = f.of ≫ T.extend g.of := by
  have h (k : Y.of ⟶ T.obj Z.of) :
      T.extend (k ≫ T.unit (T.obj Z.of)) ≫ T.extend (𝟙 (T.obj Z.of)) = T.extend k := by
    rw [T.extend_comp_of_unit, Category.comp_id]
  exact congrArg (fun k : T.obj Y.of ⟶ T.obj Z.of => f.of ≫ k) (h g.of)

end KleisliTriple

/-- **Kleisli triples and their categories.** For a Kleisli triple `T` on `C`, the objects of the
Kleisli category `Kleisli T.toMonad` correspond to the objects of `C`, its arrows from `A` to `B`
correspond to the arrows `A ⟶ T.obj B` of `C`, its identities are the units `T.unit A`, and its
composite of `f` and `g` is `f ≫ T.extend g` on underlying arrows. The mono requirement
`T.HasMonoUnit` holds exactly when every unit `T.unit A` is a monomorphism. `HEq` accounts for
the object identification in an arrow's type.

Source: Eugenio Moggi, *Notions of computation and monads*, Information and Computation
93(1):55–92 (1991), Section 1, Definitions 1.2–1.3, <https://doi.org/10.1016/0890-5401(91)90052-4>. -/
theorem kleisliCategory_spec (C : Type u) [Category.{v} C] (T : KleisliTriple C) :
    ∃ (objects : C ≃ Kleisli T.toMonad)
      (arrows : ∀ A B : C, (objects A ⟶ objects B) ≃ (A ⟶ T.obj B)),
      (∀ A : C, (objects A).of = A) ∧
      (∀ (A B : C) (f : objects A ⟶ objects B), HEq (arrows A B f) f.of) ∧
      (∀ A : C, arrows A A (𝟙 (objects A)) = T.unit A) ∧
      (∀ (A B D : C) (f : objects A ⟶ objects B) (g : objects B ⟶ objects D),
        arrows A D (f ≫ g) = arrows A B f ≫ T.extend (arrows B D g)) ∧
      (T.HasMonoUnit ↔ ∀ A, Mono (T.unit A)) :=
  ⟨⟨fun A => Kleisli.mk T.toMonad A, fun X => X.of, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => ⟨fun f => f.of, fun g => Kleisli.Hom.mk g, fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl, fun _ _ _ => HEq.rfl, fun _ => T.kleisli_id_of _,
    fun _ _ _ f g => T.kleisli_comp_of f g, T.hasMonoUnit_iff⟩

end CategoryTheory
