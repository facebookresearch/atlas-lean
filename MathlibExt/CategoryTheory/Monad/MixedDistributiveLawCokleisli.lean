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
# Co-Kleisli arrows compatible with algebra structures

Let `Λ` be a mixed distributive law of a monad `T` over a comonad `G`, and let
`Λ.liftComonadToAlgebra` be the comonad it induces on `T`-algebras, sending `(A, a)` to
`(G A, Λ_A ≫ G a)`. A morphism from `(A, a_A)` to `(B, a_B)` in the co-Kleisli category of the
lifted comonad is an algebra morphism `(G A, Λ_A ≫ G a_A) ⟶ (B, a_B)`, that is, an arrow
`p : G A ⟶ B` with `T p ≫ a_B = (Λ_A ≫ G a_A) ≫ p`. Such arrows contain the counits `ε_A` and are
closed under the co-Kleisli composition `δ ≫ G p ≫ q`.

Forgetting the algebra structures is a faithful functor to the co-Kleisli category of `G`. It
commutes with the right adjoints `Cokleisli.Adjunction.toCokleisli` and with the left adjoints
`Cokleisli.Adjunction.fromCokleisli` up to natural isomorphisms whose components are identities.
-/

@[expose] public section

namespace CategoryTheory.MixedDistributiveLaw

universe v u

variable {C : Type u} [Category.{v} C]
variable {T : Monad C} {G : Comonad C} (Λ : MixedDistributiveLaw T G)

/-- An arrow `p : G A ⟶ B` between the carriers of `T`-algebras `(A, a_A)` and `(B, a_B)` is
compatible with their algebra structures if `T p ≫ a_B = (Λ_A ≫ G a_A) ≫ p`, that is, if it is an
algebra morphism `(G A, Λ_A ≫ G a_A) ⟶ (B, a_B)`. -/
def IsAlgebraCompatible (A B : T.Algebra) (p : G.obj A.A ⟶ B.A) : Prop :=
  T.map p ≫ B.a = (Λ.app A.A ≫ G.map A.a) ≫ p

/-- The equivalence between morphisms `A ⟶ B` in the co-Kleisli category of
`Λ.liftComonadToAlgebra` and the arrows `p : G A ⟶ B` with `Λ.IsAlgebraCompatible A B p`: a
co-Kleisli morphism `f` goes to the underlying arrow `f.of.f` of its algebra morphism, and a
compatible arrow `p` goes to the co-Kleisli morphism whose algebra morphism has underlying arrow
`p`. -/
def cokleisliHomEquiv (A B : Cokleisli Λ.liftComonadToAlgebra) :
    (A ⟶ B) ≃ {p : G.obj A.of.A ⟶ B.of.A // Λ.IsAlgebraCompatible A.of B.of p} where
  toFun f := ⟨f.of.f, f.of.h⟩
  invFun p := ⟨{ f := p.1, h := p.2 }⟩
  left_inv f := by
    apply Cokleisli.hom_ext
    apply Monad.Algebra.Hom.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

/-- The counit `ε_A : G A ⟶ A` is compatible with the algebra structure of `A` on both sides:
`T ε_A ≫ a_A = (Λ_A ≫ G a_A) ≫ ε_A`. -/
theorem isAlgebraCompatible_counit (A : T.Algebra) :
    Λ.IsAlgebraCompatible A A (G.ε.app A.A) :=
  (Λ.liftCounit.app A).h

variable {Λ} in
/-- If `p : G A ⟶ B` and `q : G B ⟶ D` are compatible with the algebra structures, so is their
co-Kleisli composite `δ_A ≫ G p ≫ q : G A ⟶ D`. -/
theorem IsAlgebraCompatible.cokleisli_comp
    {A B D : T.Algebra} {p : G.obj A.A ⟶ B.A} {q : G.obj B.A ⟶ D.A}
    (hp : Λ.IsAlgebraCompatible A B p) (hq : Λ.IsAlgebraCompatible B D q) :
    Λ.IsAlgebraCompatible A D (G.δ.app A.A ≫ G.map p ≫ q) := by
  let f : Λ.liftAlgebraObj A ⟶ B := ⟨p, hp⟩
  let g : Λ.liftAlgebraObj B ⟶ D := ⟨q, hq⟩
  have h := ((Λ.liftComultiplication.app A ≫ Λ.liftFunctorToAlgebra.map f) ≫ g).h
  change T.map ((G.δ.app A.A ≫ G.map p) ≫ q) ≫ D.a =
    (Λ.app A.A ≫ G.map A.a) ≫ ((G.δ.app A.A ≫ G.map p) ≫ q) at h
  simpa only [IsAlgebraCompatible, Category.assoc] using h

/-- The functor from the co-Kleisli category of `Λ.liftComonadToAlgebra` to the co-Kleisli
category of `G` that forgets the algebra structures: it sends `(A, a)` to `A` and a co-Kleisli
morphism, an algebra morphism `f : (G A, Λ_A ≫ G a_A) ⟶ (B, a_B)`, to its underlying arrow
`f.f : G A ⟶ B`. -/
def underlyingCokleisliFunctor : Cokleisli Λ.liftComonadToAlgebra ⥤ Cokleisli G where
  obj A := Cokleisli.mk _ A.of.A
  map f := ⟨f.of.f⟩
  map_id A := by
    apply Cokleisli.hom_ext
    rfl
  map_comp f g := by
    apply Cokleisli.hom_ext
    rfl

/-- The object `Λ.underlyingCokleisliFunctor.obj A` is the carrier of the algebra `A.of`. -/
@[simp]
theorem underlyingCokleisliFunctor_obj_of (A : Cokleisli Λ.liftComonadToAlgebra) :
    (Λ.underlyingCokleisliFunctor.obj A).of = A.of.A :=
  rfl

/-- The arrow underlying `Λ.underlyingCokleisliFunctor.map f` is the underlying arrow `f.of.f` of
the algebra morphism of `f`. -/
@[simp]
theorem underlyingCokleisliFunctor_map_of {A B : Cokleisli Λ.liftComonadToAlgebra} (f : A ⟶ B) :
    (Λ.underlyingCokleisliFunctor.map f).of = f.of.f :=
  rfl

/-- `Λ.underlyingCokleisliFunctor` is faithful: two co-Kleisli morphisms of the lifted comonad with
the same underlying arrow are equal. -/
instance underlyingCokleisliFunctor_faithful : Λ.underlyingCokleisliFunctor.Faithful where
  map_injective {A B} f g h := by
    apply Cokleisli.hom_ext
    apply Monad.Algebra.Hom.ext
    have h' := congrArg Cokleisli.Hom.of h
    change f.of.f = g.of.f at h'
    exact h'

/-- The natural isomorphism `T.forget ⋙ Cokleisli.Adjunction.toCokleisli G ≅
Cokleisli.Adjunction.toCokleisli Λ.liftComonadToAlgebra ⋙ Λ.underlyingCokleisliFunctor` of
functors `T.Algebra ⥤ Cokleisli G`. Its components and their inverses are identity morphisms of the
co-Kleisli category of `G`, whose underlying arrows are the counits `ε_A : G A ⟶ A`. -/
def underlyingToCokleisliIso :
    T.forget ⋙ Cokleisli.Adjunction.toCokleisli G ≅
      Cokleisli.Adjunction.toCokleisli Λ.liftComonadToAlgebra ⋙ Λ.underlyingCokleisliFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    apply Cokleisli.hom_ext
    change (G.δ.app A.A ≫ G.map (G.ε.app A.A ≫ f.f)) ≫ G.ε.app B.A =
      (G.δ.app A.A ≫ G.map (G.ε.app A.A)) ≫ G.ε.app A.A ≫ f.f
    simp)

/-- The natural isomorphism `Λ.underlyingCokleisliFunctor ⋙ Cokleisli.Adjunction.fromCokleisli G ≅
Cokleisli.Adjunction.fromCokleisli Λ.liftComonadToAlgebra ⋙ T.forget` of functors
`Cokleisli Λ.liftComonadToAlgebra ⥤ C`. Its components and their inverses are the identities of
the objects `G A`. -/
def underlyingFromCokleisliIso :
    Λ.underlyingCokleisliFunctor ⋙ Cokleisli.Adjunction.fromCokleisli G ≅
      Cokleisli.Adjunction.fromCokleisli Λ.liftComonadToAlgebra ⋙ T.forget :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    change (G.δ.app A.of.A ≫ G.map f.of.f) ≫ 𝟙 _ =
      𝟙 _ ≫ (G.δ.app A.of.A ≫ G.map f.of.f)
    simp)

end CategoryTheory.MixedDistributiveLaw
