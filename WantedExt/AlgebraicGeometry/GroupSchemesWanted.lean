/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GroupSchemes

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj _root_.AlgebraicGeometry

universe u

/-- Multiplication over the base induces a group law on every set of relative points. -/
def hasGroupLawOnPoints {S : Scheme.{u}} (G : Over S) (m : G ⊗ G ⟶ G) : Prop :=
  ∀ T : Over S, ∃ g : Group (T ⟶ G),
    letI := g
    ∀ a b : T ⟶ G, a * b = lift a b ≫ m

/-- A morphism over the base is compatible with the group-scheme multiplications. -/
def preservesMultiplication {S : Scheme.{u}} (G H : Grp (Over S)) (f : G.X ⟶ H.X) : Prop :=
  μ[G.X] ≫ f = (f ⊗ₘ f) ≫ μ[H.X]

/-- A group scheme is smooth when its structure morphism is smooth. -/
def isSmooth {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  Smooth G.X.hom

/-- A group scheme is flat when its structure morphism is flat. -/
def isFlat {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  Flat G.X.hom

/-- A group scheme is separated when its structure morphism is separated. -/
def isSeparated {S : Scheme.{u}} (G : Grp (Over S)) : Prop :=
  IsSeparated G.X.hom

/-- Finite type over a field means locally of finite type and quasi-compact over its spectrum. -/
def isFiniteTypeOverField (k : Type u) [Field k]
    (G : Grp (Over (Spec (CommRingCat.of k)))) : Prop :=
  LocallyOfFiniteType G.X.hom ∧ QuasiCompact G.X.hom

/-- **Group schemes over a base.** A scheme `G` over an arbitrary scheme `S`, with multiplication
`m : G ×ₛ G → G` over `S`, is a group scheme precisely when the induced multiplication makes
`G(T)` a group for every scheme `T` over `S`. Equivalently, `G` has a group-object structure in
`Over S` with multiplication `m`; bundled group schemes are `Grp (Over S)`.
A morphism over `S` is a group-scheme homomorphism precisely when it preserves multiplication:
identity preservation in `IsMonHom` follows from this condition for group objects.
The refinements `isSmooth`, `isFlat`, and `isSeparated` refer to the structure morphism;
`isFiniteTypeOverField` specializes to `Spec k` for a field `k` and includes quasi-compactness.

Source: Stacks Project, Groupoid Schemes, Section 39.4, Tag 022R, Definitions 39.4.1 and 39.4.5,
and the two paragraphs following Definition 39.4.1, version of 14 July 2026,
commit `4ac4815d5a00dc2eacab7824cf4e4baafe2773ac`.
https://stacks.math.columbia.edu/tag/022R -/
theorem_wanted groupSchemeCharacterization (S : Scheme.{u}) :
    (∀ (G : Over S) (m : G ⊗ G ⟶ G),
      hasGroupLawOnPoints G m ↔ ∃ g : GrpObj G, g.mul = m) ∧
    (∀ (G H : Grp (Over S)) (f : G.X ⟶ H.X),
      IsMonHom f ↔ preservesMultiplication G H f)

end WantedExt.AlgebraicGeometry.GroupSchemes
