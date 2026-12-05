/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monad.MixedDistributiveLaw
public import MathlibExt.CategoryTheory.Monad.EilenbergMoorePresentation
public import MathlibExt.CategoryTheory.Monad.EilenbergMooreCopresentation

/-!
# Monadicity of the projections of compatible algebra–coalgebra pairs

Let `Λ` be a mixed distributive law of a monad `T` over a comonad `G` on a category `C`. A
coalgebra of the lifted comonad `Λ.liftComonadToAlgebra`, and an algebra of the lifted monad
`Λ.liftMonadToCoalgebra`, is an object `A` with a `T`-algebra structure `a` and a `G`-coalgebra
structure `c` such that `T c ≫ Λ_A ≫ G a = a ≫ c`.

* Keeping the `G`-coalgebra, `Λ.bialgebraToCoalgebra` is presented by the lifted monad through
  `Λ.coalgebraEquivAlgebra`, with identity carrier isomorphism. Its left adjoint sends `(A, c)` to
  `T A` with action `μ_A` and coaction `T c ≫ Λ_A`; it is faithful and conservative, creates the
  coequalizer of every pair whose images have a split coequalizer, and is monadic.
* Keeping the `T`-algebra, `Λ.cobialgebraToAlgebra` is copresented by the lifted comonad through
  `Λ.coalgebraEquivAlgebra.symm`, with identity carrier isomorphism. Its right adjoint sends
  `(A, a)` to `G A` with coaction `δ_A` and action `Λ_A ≫ G a`; it is faithful and conservative,
  creates the equalizer of every pair whose images have a split equalizer, and is comonadic.

## References

* J. Power and H. Watanabe, *Combining a monad and a comonad*, Theoret. Comput. Sci. 280 (2002),
  137–162.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.MixedDistributiveLaw

universe v u

variable {C : Type u} [Category.{v} C]
variable {T : Monad C} {G : Comonad C} (Λ : MixedDistributiveLaw T G)

/-- Keep the `G`-coalgebra `(A, c)` of a coalgebra `((A, a), c)` of the lifted comonad: the
functor `Λ.coalgebraToAlgebra ⋙ Λ.liftMonadToCoalgebra.forget`, which keeps underlying maps. -/
def bialgebraToCoalgebra : Λ.liftComonadToAlgebra.Coalgebra ⥤ G.Coalgebra :=
  Λ.coalgebraToAlgebra ⋙ Λ.liftMonadToCoalgebra.forget

/-- The carrier of the underlying coalgebra of `((A, a), c)` is `A`. -/
@[simp]
theorem bialgebraToCoalgebra_obj_A (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (Λ.bialgebraToCoalgebra.obj A).A = A.A.A := rfl

/-- The coaction of the underlying coalgebra of `((A, a), c)` is `c`. -/
@[simp]
theorem bialgebraToCoalgebra_obj_a (A : Λ.liftComonadToAlgebra.Coalgebra) :
    (Λ.bialgebraToCoalgebra.obj A).a = A.a.f := rfl

/-- The underlying coalgebra morphism of `f` has the underlying map of `f`. -/
@[simp]
theorem bialgebraToCoalgebra_map_f {A B : Λ.liftComonadToAlgebra.Coalgebra} (f : A ⟶ B) :
    (Λ.bialgebraToCoalgebra.map f).f = f.f.f := rfl

/-- Both projections of a compatible pair have the same carrier functor to `C`. -/
theorem bialgebraToCoalgebra_comp_forget :
    Λ.bialgebraToCoalgebra ⋙ G.forget = Λ.liftComonadToAlgebra.forget ⋙ T.forget := rfl

/-- The presentation of `Λ.bialgebraToCoalgebra` by the lifted monad `Λ.liftMonadToCoalgebra`,
with equivalence `Λ.coalgebraEquivAlgebra` and identity carrier isomorphism. -/
def bialgebraPresentation : EilenbergMoorePresentation Λ.bialgebraToCoalgebra where
  monad := Λ.liftMonadToCoalgebra
  equivalence := Λ.coalgebraEquivAlgebra
  forgetIso := Iso.refl _

/-- The free compatible pair on a `G`-coalgebra `(A, c)`: the `T`-algebra `(T A, μ_A)` with the
coaction `T c ≫ Λ_A`, and `T f` on morphisms. -/
def freeBialgebra : G.Coalgebra ⥤ Λ.liftComonadToAlgebra.Coalgebra :=
  Λ.bialgebraPresentation.free

/-- The carrier of the free compatible pair on `(A, c)` is `T A`. -/
@[simp]
theorem freeBialgebra_obj_A_A (A : G.Coalgebra) : (Λ.freeBialgebra.obj A).A.A = T.obj A.A := rfl

/-- The action of the free compatible pair on `(A, c)` is `μ_A`. -/
@[simp]
theorem freeBialgebra_obj_A_a (A : G.Coalgebra) :
    (Λ.freeBialgebra.obj A).A.a = T.μ.app A.A := rfl

/-- The coaction of the free compatible pair on `(A, c)` is `T c ≫ Λ_A`. -/
@[simp]
theorem freeBialgebra_obj_a_f (A : G.Coalgebra) :
    (Λ.freeBialgebra.obj A).a.f = T.map A.a ≫ Λ.app A.A := rfl

/-- The free compatible pair functor acts by `T` on underlying maps. -/
@[simp]
theorem freeBialgebra_map_f_f {A B : G.Coalgebra} (f : A ⟶ B) :
    (Λ.freeBialgebra.map f).f.f = T.map f.f := rfl

/-- The free compatible pair functor is left adjoint to `Λ.bialgebraToCoalgebra`. -/
def freeBialgebraAdjunction : Λ.freeBialgebra ⊣ Λ.bialgebraToCoalgebra :=
  Λ.bialgebraPresentation.adjunction

/-- Keeping the `G`-coalgebra of a compatible pair is faithful. -/
instance : Λ.bialgebraToCoalgebra.Faithful :=
  Λ.bialgebraPresentation.faithful

/-- Keeping the `G`-coalgebra of a compatible pair reflects isomorphisms. -/
instance : Λ.bialgebraToCoalgebra.ReflectsIsomorphisms :=
  Λ.bialgebraPresentation.reflectsIsomorphisms

/-- Keeping the `G`-coalgebra of a compatible pair creates the coequalizer of every pair `f, g`
whose underlying coalgebra maps have a split coequalizer. -/
instance : Monad.CreatesColimitOfIsSplitPair Λ.bialgebraToCoalgebra :=
  Λ.bialgebraPresentation.createsSplitCoequalizers

/-- Keeping the `G`-coalgebra of a compatible pair is monadic. -/
instance : MonadicRightAdjoint Λ.bialgebraToCoalgebra :=
  Λ.bialgebraPresentation.monadicRightAdjoint

/-- Keep the `T`-algebra `(A, a)` of an algebra `((A, c), a)` of the lifted monad: the functor
`Λ.algebraToCoalgebra ⋙ Λ.liftComonadToAlgebra.forget`, which keeps underlying maps. -/
def cobialgebraToAlgebra : Λ.liftMonadToCoalgebra.Algebra ⥤ T.Algebra :=
  Λ.algebraToCoalgebra ⋙ Λ.liftComonadToAlgebra.forget

/-- The carrier of the underlying algebra of `((A, c), a)` is `A`. -/
@[simp]
theorem cobialgebraToAlgebra_obj_A (A : Λ.liftMonadToCoalgebra.Algebra) :
    (Λ.cobialgebraToAlgebra.obj A).A = A.A.A := rfl

/-- The action of the underlying algebra of `((A, c), a)` is `a`. -/
@[simp]
theorem cobialgebraToAlgebra_obj_a (A : Λ.liftMonadToCoalgebra.Algebra) :
    (Λ.cobialgebraToAlgebra.obj A).a = A.a.f := rfl

/-- The underlying algebra morphism of `f` has the underlying map of `f`. -/
@[simp]
theorem cobialgebraToAlgebra_map_f {A B : Λ.liftMonadToCoalgebra.Algebra} (f : A ⟶ B) :
    (Λ.cobialgebraToAlgebra.map f).f = f.f.f := rfl

/-- The copresentation of `Λ.cobialgebraToAlgebra` by the lifted comonad
`Λ.liftComonadToAlgebra`, with equivalence `Λ.coalgebraEquivAlgebra.symm` and identity carrier
isomorphism. -/
def cobialgebraCopresentation : EilenbergMooreCopresentation Λ.cobialgebraToAlgebra where
  comonad := Λ.liftComonadToAlgebra
  equivalence := Λ.coalgebraEquivAlgebra.symm
  forgetIso := Iso.refl _

/-- The cofree compatible pair on a `T`-algebra `(A, a)`: the `G`-coalgebra `(G A, δ_A)` with the
action `Λ_A ≫ G a`, and `G f` on morphisms. -/
def cofreeCobialgebra : T.Algebra ⥤ Λ.liftMonadToCoalgebra.Algebra :=
  Λ.cobialgebraCopresentation.cofree

/-- The carrier of the cofree compatible pair on `(A, a)` is `G A`. -/
@[simp]
theorem cofreeCobialgebra_obj_A_A (A : T.Algebra) :
    (Λ.cofreeCobialgebra.obj A).A.A = G.obj A.A := rfl

/-- The coaction of the cofree compatible pair on `(A, a)` is `δ_A`. -/
@[simp]
theorem cofreeCobialgebra_obj_A_a (A : T.Algebra) :
    (Λ.cofreeCobialgebra.obj A).A.a = G.δ.app A.A := rfl

/-- The action of the cofree compatible pair on `(A, a)` is `Λ_A ≫ G a`. -/
@[simp]
theorem cofreeCobialgebra_obj_a_f (A : T.Algebra) :
    (Λ.cofreeCobialgebra.obj A).a.f = Λ.app A.A ≫ G.map A.a := rfl

/-- The cofree compatible pair functor acts by `G` on underlying maps. -/
@[simp]
theorem cofreeCobialgebra_map_f_f {A B : T.Algebra} (f : A ⟶ B) :
    (Λ.cofreeCobialgebra.map f).f.f = G.map f.f := rfl

/-- `Λ.cobialgebraToAlgebra` is left adjoint to the cofree compatible pair functor. -/
def cofreeCobialgebraAdjunction : Λ.cobialgebraToAlgebra ⊣ Λ.cofreeCobialgebra :=
  Λ.cobialgebraCopresentation.adjunction

/-- Keeping the `T`-algebra of a compatible pair is faithful. -/
instance : Λ.cobialgebraToAlgebra.Faithful :=
  Λ.cobialgebraCopresentation.faithful

/-- Keeping the `T`-algebra of a compatible pair reflects isomorphisms. -/
instance : Λ.cobialgebraToAlgebra.ReflectsIsomorphisms :=
  Λ.cobialgebraCopresentation.reflectsIsomorphisms

/-- Keeping the `T`-algebra of a compatible pair creates the equalizer of every pair `f, g` whose
underlying algebra maps have a split equalizer. -/
instance : Comonad.CreatesLimitOfIsCosplitPair Λ.cobialgebraToAlgebra :=
  Λ.cobialgebraCopresentation.createsCosplitEqualizers

/-- Keeping the `T`-algebra of a compatible pair is comonadic. -/
instance : ComonadicLeftAdjoint Λ.cobialgebraToAlgebra :=
  Λ.cobialgebraCopresentation.comonadicLeftAdjoint

end CategoryTheory.MixedDistributiveLaw
