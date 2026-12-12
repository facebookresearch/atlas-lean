/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Subobject.Classifier.Defs
public import Mathlib.Order.Heyting.Hom

/-!
# Subobject lattices in a topos are Heyting algebras

The wanted statement `subobject_heytingAlgebra`: in an elementary topos every subobject poset
`Subobject A` is a Heyting algebra, pullback is a Heyting algebra morphism, every power object
`Ω^A` is an internal Heyting algebra naturally in `A`, and so is the subobject classifier `Ω`,
whose negation is the characteristic map of `false`.

Mathlib gives `Subobject A` a lattice only in the presence of images and binary coproducts, and
has neither power objects nor internal Heyting algebras, so the helpers below name the subobject
that a map into `Ω` classifies, the power object `Ω^A`, and the subobject of `A ⊗ T` that a
generalized element `T ⟶ Ω^A` names.
-/

@[expose] public noncomputable section

namespace WantedExt.CategoryTheory.SubobjectHeytingWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

universe v u

variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] [CartesianMonoidalCategory E]
  [MonoidalClosed E] [HasSubobjectClassifier E]

/-- The subobject of `X` that a map `φ : X ⟶ Ω` into the subobject classifier classifies: the
pullback along `φ` of the subobject `truth : Ω₀ ⟶ Ω`. -/
def classified {X : E} (φ : X ⟶ HasSubobjectClassifier.Ω E) : Subobject X :=
  (Subobject.pullback φ).obj (Subobject.mk (HasSubobjectClassifier.truth E))

/-- The power object `PA = Ω^A`, the internal hom from `A` to the subobject classifier. -/
abbrev powerObj (A : E) : E :=
  (ihom A).obj (HasSubobjectClassifier.Ω E)

/-- The subobject of `A ⊗ T` named by a generalized element `f : T ⟶ PA`: the subobject that the
uncurried map `A ⊗ T ⟶ Ω` classifies. -/
def named {A T : E} (f : T ⟶ powerObj A) : Subobject (A ⊗ T) :=
  classified (MonoidalClosed.uncurry f)

/-- **Subobject lattices in a topos are Heyting algebras.** Let $\mathcal E$ be an elementary
topos. For every object $A$, the partially ordered set $\mathrm{Sub}(A)$ of subobjects of $A$ is
a Heyting algebra, and this structure is natural in $A$: pullback along any arrow $k:A\to B$ is a
morphism of Heyting algebras $k^{-1}:\mathrm{Sub}(B)\to\mathrm{Sub}(A)$. Internally, for every
object $A$ the power object $PA$ is an internal Heyting algebra, naturally in $A$; in particular
so is the subobject classifier $\Omega=P1$, with operations
$\wedge,\vee,\Rightarrow:\Omega\times\Omega\to\Omega$ and the negation $\neg:\Omega\to\Omega$.
The negation is the characteristic map of $\mathrm{false}:1\to\Omega$, where $\mathrm{false}$
classifies $0\rightarrowtail1$.

In Lean the topos is given by its finite limits, a cartesian monoidal structure, a monoidal
closed structure for it and a subobject classifier `truth : Ω₀ ⟶ Ω`, with `Ω₀` terminal. The
Heyting algebra on each `Subobject A` is one whose order is the order of subobjects, and pullback
along `k` agrees with a Heyting algebra morphism. The power object is `PA = Ω^A`, with
`P k : PB ⟶ PA` the precomposition `(MonoidalClosed.pre k).app Ω`. Its internal Heyting algebra
structure is given by maps `meet join imp : PA ⊗ PA ⟶ PA` and `top bot : 𝟙_ ⟶ PA` described on
generalized elements: for all `f g : T ⟶ PA`, the subobject of `A ⊗ T` named by
`lift f g ≫ meet` is the meet of those named by `f` and `g`, and likewise for join, implication,
top and bottom; naturality says that `P k` commutes with these maps. The operations on `Ω` are
stated on `Ω` itself, not on `P1`, which is only isomorphic to it: maps
`conj disj impl : Ω ⊗ Ω ⟶ Ω` and `neg : Ω ⟶ Ω` such that, for all `f g : T ⟶ Ω`, the subobject of
`T` classified by `lift f g ≫ conj` is the meet of those classified by `f` and `g`, and likewise
for join and implication, while `f ≫ neg` classifies the complement. Finally `fls : Ω₀ ⟶ Ω`
(false) classifies `0 ↣ Ω₀` for every initial object `0`, and `neg` classifies `fls`.

Source: S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
Theory*, Universitext, Springer, 1992,
[doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §IV.8, Theorem 1
(External) and Theorem 1 (Internal), and (14)–(16) for $\mathrm{false}$ and $\neg$ (as cited on
the page). -/
theorem_wanted subobject_heytingAlgebra :
    ∃ H : ∀ A : E, HeytingAlgebra (Subobject A),
      (∀ (A : E) (S S' : Subobject A), @LE.le _ (H A).toLE S S' ↔ S ≤ S') ∧
      (∀ {A B : E} (k : A ⟶ B), ∃ φ : @HeytingHom (Subobject B) (Subobject A) (H B) (H A),
        ∀ S, φ S = (Subobject.pullback k).obj S) ∧
      (∃ (meet join imp : ∀ A : E, powerObj A ⊗ powerObj A ⟶ powerObj A)
          (top bot : ∀ A : E, 𝟙_ E ⟶ powerObj A),
        (∀ (A T : E) (f g : T ⟶ powerObj A),
          named (lift f g ≫ meet A) = @Min.min _ (H (A ⊗ T)).toMin (named f) (named g) ∧
          named (lift f g ≫ join A) = @Max.max _ (H (A ⊗ T)).toMax (named f) (named g) ∧
          named (lift f g ≫ imp A) = @HImp.himp _ (H (A ⊗ T)).toHImp (named f) (named g) ∧
          named (toUnit T ≫ top A) = @Top.top _ (H (A ⊗ T)).toTop ∧
          named (toUnit T ≫ bot A) = @Bot.bot _ (H (A ⊗ T)).toBot) ∧
        (∀ {A B : E} (k : A ⟶ B),
          let Pk := (MonoidalClosed.pre k).app (HasSubobjectClassifier.Ω E)
          (Pk ⊗ₘ Pk) ≫ meet A = meet B ≫ Pk ∧
          (Pk ⊗ₘ Pk) ≫ join A = join B ≫ Pk ∧
          (Pk ⊗ₘ Pk) ≫ imp A = imp B ≫ Pk ∧
          top B ≫ Pk = top A ∧
          bot B ≫ Pk = bot A)) ∧
      (∃ (conj disj impl : HasSubobjectClassifier.Ω E ⊗ HasSubobjectClassifier.Ω E ⟶
            HasSubobjectClassifier.Ω E)
          (neg : HasSubobjectClassifier.Ω E ⟶ HasSubobjectClassifier.Ω E)
          (fls : HasSubobjectClassifier.Ω₀ E ⟶ HasSubobjectClassifier.Ω E),
        (∀ (T : E) (f g : T ⟶ HasSubobjectClassifier.Ω E),
          classified (lift f g ≫ conj) =
            @Min.min _ (H T).toMin (classified f) (classified g) ∧
          classified (lift f g ≫ disj) =
            @Max.max _ (H T).toMax (classified f) (classified g) ∧
          classified (lift f g ≫ impl) =
            @HImp.himp _ (H T).toHImp (classified f) (classified g) ∧
          classified (f ≫ neg) = @Compl.compl _ (H T).toCompl (classified f)) ∧
        (∀ (I : E) (hI : IsInitial I),
          IsPullback (hI.to (HasSubobjectClassifier.Ω₀ E)) (hI.to (HasSubobjectClassifier.Ω₀ E))
            fls (HasSubobjectClassifier.truth E)) ∧
        IsPullback fls (𝟙 (HasSubobjectClassifier.Ω₀ E)) neg (HasSubobjectClassifier.truth E))

end WantedExt.CategoryTheory.SubobjectHeytingWanted
