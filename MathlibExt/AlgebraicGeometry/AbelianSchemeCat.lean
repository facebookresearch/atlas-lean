/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Abelian schemes, abelian varieties and isogenies

An abelian scheme over a scheme `S` is a group scheme `π : A ⟶ S`, that is, a group object in the
category of schemes over `S`, such that `π` is smooth and proper and has geometrically connected
fibres. Commutativity of the group law is not part of the definition here;
`MathlibExt.AlgebraicGeometry.AbelianSchemes.AbelianScheme` is a bundled variant that also
requires it.

This file defines the property `abelianSchemeProperty S` of group schemes over `S`, the category
`AbelianSchemeCat S` of abelian schemes over `S` and their homomorphisms, the category
`AbelianVarietyCat k` of abelian varieties over a field `k`, and isogenies
(`AbelianSchemeCat.IsIsogeny`).

## References

* D. Mumford, *Geometric Invariant Theory*, Ergebnisse der Mathematik 34, Springer, 1965,
  Definition 6.1.
* D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of
  7 March 2023), Definition 2.3.1.
* C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups: density of Hecke
  orbits, and a conjecture of Grothendieck*, arXiv:math/0701479v1, (10.12).
-/

@[expose] public section

namespace MathlibExt

open CategoryTheory AlgebraicGeometry

universe u

/-- The abelian schemes among the group schemes over a scheme `S`. A group scheme over `S` is a
group object `A` in the category of schemes over `S`, with structure morphism `π : A ⟶ S` and with
multiplication `A ×_S A ⟶ A`, inverse `A ⟶ A` and zero section `S ⟶ A` over `S`. It is an abelian
scheme when `π` is smooth and proper and has geometrically connected fibres: for every field `K`
and every morphism `Spec K ⟶ S`, the fibre product `A ×_S Spec K` is connected (Mathlib's
`GeometricallyConnected`). The group law is not required to be commutative.

Sources: D. Mumford, *Geometric Invariant Theory*, 1965, Definition 6.1; D. Robert, *Theory of
abelian varieties and their moduli spaces*, draft of 7 March 2023, Definition 2.3.1. -/
def abelianSchemeProperty (S : Scheme.{u}) : ObjectProperty (Grp (Over S)) :=
  fun A => Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- The category of abelian schemes over a scheme `S`: the full subcategory of group schemes over
`S` that are abelian schemes (`abelianSchemeProperty`), that is, whose structure morphism
`π : A ⟶ S` is smooth and proper and has geometrically connected fibres, with no commutativity
required of the group law. A morphism `A ⟶ B` in it, a homomorphism of abelian schemes over `S`,
is a morphism of group schemes over `S`: a morphism `A ⟶ B` of schemes over `S` that is compatible
with the zero sections and with the multiplications. -/
abbrev AbelianSchemeCat (S : Scheme.{u}) : Type _ :=
  (abelianSchemeProperty S).FullSubcategory

/-- The category of abelian varieties over a field `k`: the abelian schemes over `Spec k` and their
homomorphisms (`AbelianSchemeCat (Spec k)`). An abelian variety over `k` is thus a group scheme
over `Spec k` that is smooth, proper and geometrically connected over `k`; commutativity of the
group law is not required. -/
abbrev AbelianVarietyCat (k : Type u) [Field k] : Type _ :=
  AbelianSchemeCat (Spec (CommRingCat.of k))

namespace AbelianSchemeCat

variable {S : Scheme.{u}}

instance (A : AbelianSchemeCat S) : Smooth A.obj.X.hom := A.property.1

instance (A : AbelianSchemeCat S) : IsProper A.obj.X.hom := A.property.2.1

instance (A : AbelianSchemeCat S) : GeometricallyConnected A.obj.X.hom := A.property.2.2

/-- An isogeny `φ : A ⟶ B` of abelian schemes over a scheme `S`: a homomorphism of abelian schemes
over `S` whose underlying morphism of schemes `A ⟶ B` is finite and surjective.

Source: C.-L. Chai and F. Oort, *Moduli of abelian varieties and p-divisible groups*,
arXiv:math/0701479v1, (10.12). -/
def IsIsogeny {A B : AbelianSchemeCat S} (φ : A ⟶ B) : Prop :=
  IsFinite φ.hom.hom.hom.left ∧ Surjective φ.hom.hom.hom.left

end AbelianSchemeCat

end MathlibExt
