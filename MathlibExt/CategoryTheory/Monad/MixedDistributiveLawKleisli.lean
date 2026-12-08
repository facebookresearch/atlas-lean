/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.MixedDistributiveLaw
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Kleisli arrows compatible with coalgebra structures

Let `Λ` be a mixed distributive law of a monad `T` over a comonad `G`, and let
`Λ.liftMonadToCoalgebra` be the monad it induces on `G`-coalgebras, sending `(A, c)` to
`(T A, T c ≫ Λ_A)`. A morphism from `(A, c_A)` to `(B, c_B)` in the Kleisli category of the lifted
monad is a coalgebra morphism `(A, c_A) ⟶ (T B, T c_B ≫ Λ_B)`, that is, an arrow `p : A ⟶ T B`
with `c_A ≫ G p = p ≫ T c_B ≫ Λ_B`. Such arrows contain the units `η_A` and are closed under the
Kleisli composition `p ≫ T q ≫ μ`.

Forgetting the coalgebra structures is a faithful functor to the Kleisli category of `T`. It
commutes with the left adjoints `Kleisli.Adjunction.toKleisli` and with the right adjoints
`Kleisli.Adjunction.fromKleisli` up to natural isomorphisms whose components are identities.
-/

@[expose] public section

namespace CategoryTheory.MixedDistributiveLaw

universe v u

variable {C : Type u} [Category.{v} C]
variable {T : Monad C} {G : Comonad C} (Λ : MixedDistributiveLaw T G)

/-- An arrow `p : A ⟶ T B` between the carriers of `G`-coalgebras `(A, c_A)` and `(B, c_B)` is
compatible with their coalgebra structures if `c_A ≫ G p = p ≫ T c_B ≫ Λ_B`, that is, if it is a
coalgebra morphism `(A, c_A) ⟶ (T B, T c_B ≫ Λ_B)`. -/
def IsCoalgebraCompatible (A B : G.Coalgebra) (p : A.A ⟶ T.obj B.A) : Prop :=
  A.a ≫ G.map p = p ≫ T.map B.a ≫ Λ.app B.A

/-- The equivalence between morphisms `A ⟶ B` in the Kleisli category of
`Λ.liftMonadToCoalgebra` and the arrows `p : A ⟶ T B` with `Λ.IsCoalgebraCompatible A B p`: a
Kleisli morphism `f` goes to the underlying arrow `f.of.f` of its coalgebra morphism, and a
compatible arrow `p` goes to the Kleisli morphism whose coalgebra morphism has underlying arrow
`p`. -/
def kleisliHomEquiv (A B : Kleisli Λ.liftMonadToCoalgebra) :
    (A ⟶ B) ≃ {p : A.of.A ⟶ T.obj B.of.A // Λ.IsCoalgebraCompatible A.of B.of p} where
  toFun f := ⟨f.of.f, f.of.h⟩
  invFun p := ⟨{ f := p.1, h := p.2 }⟩
  left_inv f := by
    apply Kleisli.hom_ext
    apply Comonad.Coalgebra.Hom.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The unit `η_A : A ⟶ T A` is compatible with the coalgebra structure of `A` on both sides:
`c_A ≫ G η_A = η_A ≫ T c_A ≫ Λ_A`. -/
theorem isCoalgebraCompatible_unit (A : G.Coalgebra) :
    Λ.IsCoalgebraCompatible A A (T.η.app A.A) :=
  (Λ.liftUnit.app A).h

variable {Λ} in
/-- If `p : A ⟶ T B` and `q : B ⟶ T D` are compatible with the coalgebra structures, so is their
Kleisli composite `p ≫ T q ≫ μ_D : A ⟶ T D`. -/
theorem IsCoalgebraCompatible.kleisli_comp
    {A B D : G.Coalgebra} {p : A.A ⟶ T.obj B.A} {q : B.A ⟶ T.obj D.A}
    (hp : Λ.IsCoalgebraCompatible A B p) (hq : Λ.IsCoalgebraCompatible B D q) :
    Λ.IsCoalgebraCompatible A D (p ≫ T.map q ≫ T.μ.app D.A) := by
  let fp : Kleisli.mk Λ.liftMonadToCoalgebra A ⟶ Kleisli.mk _ B := ⟨{ f := p, h := hp }⟩
  let fq : Kleisli.mk Λ.liftMonadToCoalgebra B ⟶ Kleisli.mk _ D := ⟨{ f := q, h := hq }⟩
  have h := (fp ≫ fq).of.h
  change A.a ≫ G.map (p ≫ T.map q ≫ T.μ.app D.A) =
      (p ≫ T.map q ≫ T.μ.app D.A) ≫ T.map D.a ≫ Λ.app D.A at h
  exact h

/-- The functor from the Kleisli category of `Λ.liftMonadToCoalgebra` to the Kleisli category of
`T` that forgets the coalgebra structures: it sends `(A, c)` to `A` and a Kleisli morphism, a
coalgebra morphism `f : (A, c_A) ⟶ (T B, T c_B ≫ Λ_B)`, to its underlying arrow
`f.f : A ⟶ T B`. -/
def underlyingKleisliFunctor : Kleisli Λ.liftMonadToCoalgebra ⥤ Kleisli T where
  obj A := Kleisli.mk _ A.of.A
  map f := ⟨f.of.f⟩
  map_id A := by
    apply Kleisli.hom_ext
    rfl
  map_comp f g := by
    apply Kleisli.hom_ext
    rfl

/-- The object `Λ.underlyingKleisliFunctor.obj A` is the carrier of the coalgebra `A.of`. -/
@[simp]
theorem underlyingKleisliFunctor_obj_of (A : Kleisli Λ.liftMonadToCoalgebra) :
    (Λ.underlyingKleisliFunctor.obj A).of = A.of.A :=
  rfl

/-- The arrow underlying `Λ.underlyingKleisliFunctor.map f` is the underlying arrow `f.of.f` of
the coalgebra morphism of `f`. -/
@[simp]
theorem underlyingKleisliFunctor_map_of {A B : Kleisli Λ.liftMonadToCoalgebra} (f : A ⟶ B) :
    (Λ.underlyingKleisliFunctor.map f).of = f.of.f :=
  rfl

/-- `Λ.underlyingKleisliFunctor` is faithful: two Kleisli morphisms of the lifted monad with the
same underlying arrow are equal. -/
instance underlyingKleisliFunctor_faithful : Λ.underlyingKleisliFunctor.Faithful where
  map_injective {A B} f g h := by
    apply Kleisli.hom_ext
    apply Comonad.Coalgebra.Hom.ext
    have h' := congrArg Kleisli.Hom.of h
    change f.of.f = g.of.f at h'
    exact h'

/-- The natural isomorphism `G.forget ⋙ Kleisli.Adjunction.toKleisli T ≅
Kleisli.Adjunction.toKleisli Λ.liftMonadToCoalgebra ⋙ Λ.underlyingKleisliFunctor` of functors
`G.Coalgebra ⥤ Kleisli T`. Its components and their inverses are identity morphisms of the
Kleisli category of `T`, whose underlying arrows are the units `η_A : A ⟶ T A`. -/
def underlyingToKleisliIso :
    G.forget ⋙ Kleisli.Adjunction.toKleisli T ≅
      Kleisli.Adjunction.toKleisli Λ.liftMonadToCoalgebra ⋙ Λ.underlyingKleisliFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    apply Kleisli.hom_ext
    change (f.f ≫ T.η.app B.A) ≫ T.map (T.η.app B.A) ≫ T.μ.app B.A =
      T.η.app A.A ≫ T.map (f.f ≫ T.η.app B.A) ≫ T.μ.app B.A
    simpa using T.η.naturality f.f)

/-- The natural isomorphism `Λ.underlyingKleisliFunctor ⋙ Kleisli.Adjunction.fromKleisli T ≅
Kleisli.Adjunction.fromKleisli Λ.liftMonadToCoalgebra ⋙ G.forget` of functors
`Kleisli Λ.liftMonadToCoalgebra ⥤ C`. Its components and their inverses are the identities of
the objects `T A`. -/
def underlyingFromKleisliIso :
    Λ.underlyingKleisliFunctor ⋙ Kleisli.Adjunction.fromKleisli T ≅
      Kleisli.Adjunction.fromKleisli Λ.liftMonadToCoalgebra ⋙ G.forget :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    change (T.map f.of.f ≫ T.μ.app B.of.A) ≫ 𝟙 _ =
      𝟙 _ ≫ (T.map f.of.f ≫ T.μ.app B.of.A)
    simp)

end CategoryTheory.MixedDistributiveLaw
